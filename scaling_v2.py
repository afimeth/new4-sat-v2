"""Scaling test v2 for the "p=np" SAT line (what-if mode, not a proof attempt).

Changes from v1:
- families: random 3-SAT at m = 4.26 n (incl. n <= 20), pigeonhole PHP(h+1, h) (UNSAT, exponential
  for resolution), Tseitin parity on random 3-regular graphs with odd charge (UNSAT, hard for resolution)
- modes per instance:
    fresh  = Z3 on the raw formula
    cold   = T1-T4 ladder, then Z3 on the reduced formula (or UNSAT if the ladder refutes it); all time counted
    warm   = an equivalent variant is queried after the original was solved cold: ladder + cache lookup;
             a miss falls back to cold solving. Cache construction time is counted in the cold run.
- correctness: every SAT answer's model is checked clause by clause on the formula it answers;
  every answer is cross-checked with CaDiCaL (pysat). UNSAT evidence = two independent solvers agree
  (labelled as agreement, not a proof certificate).
- statistics: p50/p95 per (family, n, mode, answer); timeouts are right-censored: the median is reported
  only when fewer than half the runs timed out, otherwise ">timeout"; fits use only censored-safe medians
  and report their finite n-range.

usage: .venv/bin/python scaling_v2.py [--budget-s 7200] [--timeout 120] [--k 8] [--seed 20261122]
"""
from __future__ import annotations

import argparse, json, math, random, resource, statistics, time
import z3
from pysat.solvers import Cadical153
from tladder import ladder

# ---------------------------------------------------------------- families

def rand3(n, rng, ratio=4.26):
    F = []
    for _ in range(round(ratio * n)):
        vs = rng.sample(range(1, n + 1), 3)
        F.append([v if rng.random() < .5 else -v for v in vs])
    return n, F


def php(h, rng=None):
    """h+1 pigeons, h holes. var(p, j) = p*h + j + 1."""
    v = lambda p, j: p * h + j + 1
    F = [[v(p, j) for j in range(h)] for p in range(h + 1)]
    for j in range(h):
        for p in range(h + 1):
            for q in range(p + 1, h + 1):
                F.append([-v(p, j), -v(q, j)])
    return (h + 1) * h, F


def tseitin(nv, rng):
    """Random 3-regular graph on nv (even) vertices, odd total charge -> UNSAT. One variable per edge."""
    while True:
        stubs = [x for x in range(nv) for _ in range(3)]
        rng.shuffle(stubs)
        edges = [(stubs[i], stubs[i + 1]) for i in range(0, len(stubs), 2)]
        if all(a != b for a, b in edges) and len(set(map(lambda e: tuple(sorted(e)), edges))) == len(edges):
            break
    inc = {x: [] for x in range(nv)}
    for i, (a, b) in enumerate(edges):
        inc[a].append(i + 1); inc[b].append(i + 1)
    charge = [0] * nv; charge[rng.randrange(nv)] = 1           # odd total
    F = []
    for x in range(nv):
        vs = inc[x]
        for mask in range(1 << len(vs)):
            if bin(mask).count("1") % 2 == charge[x]:
                continue
            F.append([-v if (mask >> i) & 1 else v for i, v in enumerate(vs)])
    return len(edges), F


FAMILIES = {
    "rand3": (rand3, [10, 15, 20, 50, 100, 150, 200, 250, 300]),
    "php": (php, [4, 5, 6, 7, 8, 9, 10]),
    "tseitin": (tseitin, [10, 14, 18, 22, 26, 30, 34, 38]),
}

# ---------------------------------------------------------------- solving

def z3_solve(n, F, timeout_s):
    s = z3.Solver(); s.set("timeout", int(timeout_s * 1000))
    x = [None] + [z3.Bool(f"x{i}") for i in range(1, n + 1)]
    for c in F:
        s.add(z3.Or([x[l] if l > 0 else z3.Not(x[-l]) for l in c]) if c else z3.BoolVal(False))
    t = time.perf_counter(); r = str(s.check()); dt = time.perf_counter() - t
    model = None
    if r == "sat":
        m = s.model(); model = {i for i in range(1, n + 1) if z3.is_true(m.eval(x[i], model_completion=True))}
    return r, dt, model


def satisfies(F, true_vars):
    return all(any((l > 0) == (abs(l) in true_vars) for l in c) for c in F)


def cadical(F):
    with Cadical153(bootstrap_with=F) as s:
        return "sat" if s.solve() else "unsat"


def variant(F, rng):
    """Equivalent variant: shuffled clauses and literals, one duplicate, one subsumed superset clause."""
    G = [list(c) for c in F]
    for c in G:
        rng.shuffle(c)
    if G:
        G.append(list(rng.choice(G)))
        base = list(rng.choice([c for c in G if c]))
        extra = rng.randrange(1, max(abs(l) for c in F for l in c) + 1)
        if extra not in map(abs, base):
            G.append(base + [extra])
    rng.shuffle(G)
    return G

# ---------------------------------------------------------------- one instance

def run_instance(fam, size, n, F, rng, timeout):
    rows = []
    truth = cadical(F)
    # fresh
    r, dt, model = z3_solve(n, F, timeout)
    rows.append(dict(mode="fresh", answer=r, s=dt, solver_calls=1,
                     witness_ok=(satisfies(F, model) if model is not None else None)))
    # cold: ladder then solve reduced (cache construction = storing the answer, counted here)
    t0 = time.perf_counter(); keys = list(ladder(n, F, upto=4)); tl = time.perf_counter() - t0
    key = keys[-1][1]; red = key[2]
    if red == ("UNSAT",):
        rc, dc, mc, calls = "unsat", 0.0, None, 0
    else:
        rc, dc, mc = z3_solve(n, [list(c) for c in red], timeout); calls = 1
    cache = {key: (rc, mc)} if rc in ("sat", "unsat") else {}  # never cache a timeout
    rows.append(dict(mode="cold", answer=rc, s=tl + dc, ladder_s=tl, solver_calls=calls,
                     witness_ok=(satisfies(F, mc) if mc is not None else None)))
    # warm: equivalent variant, ladder + lookup
    G = variant(F, rng)
    t0 = time.perf_counter(); kg = list(ladder(n, G, upto=4))[-1][1]; tw = time.perf_counter() - t0
    hit = kg in cache
    if hit:
        rw, mw = cache[kg]; dw = 0.0; calls = 0
    else:
        red = kg[2]
        rw, dw, mw = ("unsat", 0.0, None) if red == ("UNSAT",) else z3_solve(n, [list(c) for c in red], timeout)
        calls = 0 if red == ("UNSAT",) else 1
    rows.append(dict(mode="warm", answer=rw, s=tw + dw, ladder_s=tw, solver_calls=calls, cache_hit=hit,
                     witness_ok=(satisfies(G, mw) if mw is not None else None)))
    for row in rows:
        row.update(family=fam, size=size, n=n, clauses=len(F), truth_cadical=truth,
                   correct=(row["answer"] == truth) if row["answer"] in ("sat", "unsat") else None)
    return rows

# ---------------------------------------------------------------- stats

def pct(xs, q):
    xs = sorted(xs); i = min(len(xs) - 1, max(0, math.ceil(q * len(xs)) - 1)); return xs[i]


def censored_median(times, timeouts):
    """times: completed run times; timeouts: count of right-censored runs (all >= cap)."""
    total = len(times) + timeouts
    if timeouts * 2 >= total:
        return None
    return pct(times + [math.inf] * timeouts, 0.5)


def fit(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((a - mx) ** 2 for a in xs); sxy = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    b = sxy / sxx; a = my - b * mx
    ss = sum((y - my) ** 2 for y in ys); se = sum((y - a - b * x) ** 2 for x, y in zip(xs, ys))
    return b, (1 - se / ss) if ss else 1.0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--seed", type=int, default=20261122)
    ap.add_argument("--families", default="rand3,php,tseitin")
    ap.add_argument("--budget-s", type=float, default=4 * 3600, help="stop growing a family once one size takes this long")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    out = open("v2_rows.jsonl", "w"); summary = []
    for fam in a.families.split(","):
        gen, sizes = FAMILIES[fam]
        for size in sizes:
            t_size = time.perf_counter(); rows = []
            k = 1 if fam == "php" else a.k               # PHP is deterministic
            for i in range(k):
                n, F = gen(size, rng)
                for row in run_instance(fam, size, n, F, rng, a.timeout):
                    row["i"] = i; out.write(json.dumps(row) + "\n"); rows.append(row)
                out.flush()
            for mode in ("fresh", "cold", "warm"):
                R = [r for r in rows if r["mode"] == mode]
                done = [r["s"] for r in R if r["answer"] != "unknown"]; to = sum(r["answer"] == "unknown" for r in R)
                s = dict(family=fam, size=size, n=R[0]["n"], mode=mode, runs=len(R), timeouts=to,
                         p50=censored_median(done, to), p95=(pct(done, .95) if done and not to else None),
                         p50_sat=(statistics.median([r["s"] for r in R if r["answer"] == "sat"]) if any(r["answer"] == "sat" for r in R) else None),
                         p50_unsat=(statistics.median([r["s"] for r in R if r["answer"] == "unsat"]) if any(r["answer"] == "unsat" for r in R) else None),
                         wrong=sum(r["correct"] is False for r in R),
                         bad_witness=sum(r["witness_ok"] is False for r in R),
                         cache_hits=sum(bool(r.get("cache_hit")) for r in R),
                         solver_calls=sum(r["solver_calls"] for r in R),
                         peak_rss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1))
                summary.append(s); print(json.dumps(s), flush=True)
            if time.perf_counter() - t_size > a.budget_s or all(r["answer"] == "unknown" for r in rows if r["mode"] == "fresh"):
                print(json.dumps(dict(family=fam, stopped_at=size, reason="budget or all fresh timed out")), flush=True)
                break
    fits = []
    for fam in a.families.split(","):
        for mode in ("fresh", "cold", "warm"):
            pts = [(s["n"], s["p50"]) for s in summary if s["family"] == fam and s["mode"] == mode and s["p50"] and s["p50"] > 0.01]
            if len(pts) < 3:
                fits.append(dict(family=fam, mode=mode, note="fewer than 3 censored-safe points above 10 ms")); continue
            xs, ys = [p[0] for p in pts], [math.log(p[1]) for p in pts]
            be, re_ = fit(xs, ys); bp, rp = fit([math.log(x) for x in xs], ys)
            fits.append(dict(family=fam, mode=mode, n_range=[min(xs), max(xs)], points=len(pts),
                             exp_growth_per_var=round(math.exp(be), 4), exp_r2=round(re_, 3),
                             poly_degree=round(bp, 2), poly_r2=round(rp, 3),
                             better=("exponential" if re_ > rp else "polynomial")))
    for f in fits:
        print(json.dumps(f), flush=True)
    json.dump(dict(args=vars(a), z3=z3.get_version_string(), summary=summary, fits=fits),
              open("v2_summary.json", "w"), indent=1)


if __name__ == "__main__":
    main()
