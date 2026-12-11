"""v4: Tseitin with Gaussian elimination. Design note:

"The key question is not whether a lock has a key. It is whether finding that key costs less than solving the
original problem." So every step of the Gauss path is timed from the raw CNF, nothing is taken from the generator:

  1. XOR recovery: group clauses by their variable set; a group of k variables with 2^(k-1) clauses whose forbidden
     assignments all share one parity is exactly one XOR constraint. Any clause not in such a group is "leftover".
  2. Gaussian elimination over GF(2) (rows as Python int bitsets), tracking which original XORs each row combines.
  3. Answer + certificate:
       UNSAT -> the set of original XOR constraints whose sum is 0 = 1; re-checked independently (a real, checkable
                certificate, unlike solver agreement);
       SAT   -> a solution of the XOR system, checked clause by clause against the original CNF.
     If leftover clauses exist the Gauss path declines (answer "declined"), it never guesses.

Compared against fresh CaDiCaL (pysat, in a killable subprocess) on the SAME instances. Two families: Tseitin with odd
charge (UNSAT) and even charge (SAT control). CaDiCaL stops growing once all its runs time out; Gauss keeps going.

usage: .venv/bin/python scaling_v4_gauss.py [--k 6] [--timeout 300]
"""
from __future__ import annotations

import argparse, json, multiprocessing as mp, random, statistics, time
from pysat.solvers import Cadical153
from scaling_v2 import satisfies

SIZES = [40, 60, 80, 100, 120, 160, 200, 300, 500, 1000, 2000, 5000]


def tseitin(nv, rng, odd=True):
    while True:
        stubs = [x for x in range(nv) for _ in range(3)]
        rng.shuffle(stubs)
        edges = [(stubs[i], stubs[i + 1]) for i in range(0, len(stubs), 2)]
        if all(a != b for a, b in edges) and len({tuple(sorted(e)) for e in edges}) == len(edges):
            break
    inc = {x: [] for x in range(nv)}
    for i, (a, b) in enumerate(edges):
        inc[a].append(i + 1); inc[b].append(i + 1)
    charge = [0] * nv
    if odd:
        charge[rng.randrange(nv)] = 1
    else:                                                       # even total: SAT
        a, b = rng.sample(range(nv), 2); charge[a] = charge[b] = 1
    F = []
    for x in range(nv):
        vs = inc[x]
        for mask in range(1 << len(vs)):
            if bin(mask).count("1") % 2 == charge[x]:
                continue
            F.append([-v if (mask >> i) & 1 else v for i, v in enumerate(vs)])
    rng.shuffle(F)
    return len(edges), F


# ---------------------------------------------------------------- Gauss path (from the raw CNF)

def recover_xors(F):
    groups = {}
    for c in F:
        groups.setdefault(frozenset(abs(l) for l in c), set()).add(frozenset(c))
    xors, leftover = [], 0
    for vs, cls in groups.items():
        k = len(vs)
        par = set()
        ok = all(len(c) == k for c in cls)
        if ok:
            for c in cls:                                         # forbidden assignment: var true iff literal negative
                par.add(sum(1 for l in c if l < 0) % 2)
        if ok and len(cls) == 1 << (k - 1) and len(par) == 1:
            mask = 0
            for v in vs:
                mask |= 1 << v
            xors.append((mask, 1 - par.pop()))                 # parity(vars) = rhs
        else:
            leftover += len(cls)
    return xors, leftover


def gauss(xors, n):
    """Returns ("unsat", combo) where combo is a bitmask over xors summing to 0 = 1, or ("sat", true_vars)."""
    rows = [(m, r, 1 << i) for i, (m, r) in enumerate(xors)]
    pivots = []                                                 # (pivot_bit, mask, rhs, combo)
    for m, r, cb in rows:
        for pb, pm, pr, pc in pivots:
            if m >> pb & 1:
                m ^= pm; r ^= pr; cb ^= pc
        if m == 0:
            if r:
                return "unsat", cb
            continue
        pb = m.bit_length() - 1
        # keep pivots reduced so later rows only need one pass
        pivots = [(qb, qm ^ m, qr ^ r, qc ^ cb) if qm >> pb & 1 else (qb, qm, qr, qc) for qb, qm, qr, qc in pivots]
        pivots.append((pb, m, r, cb))
    true_vars = set()
    for pb, pm, pr, pc in pivots:                               # free vars = 0; fully reduced -> pivot = rhs
        if pr:
            true_vars.add(pb)
    return "sat", true_vars


def check_unsat_certificate(xors, combo):
    m = r = 0
    for i, (xm, xr) in enumerate(xors):
        if combo >> i & 1:
            m ^= xm; r ^= xr
    return m == 0 and r == 1


def gauss_path(n, F):
    t = time.perf_counter()
    xors, leftover = recover_xors(F); t_rec = time.perf_counter() - t
    if leftover:
        return dict(answer="declined", s=time.perf_counter() - t, recover_s=t_rec, xors=len(xors), leftover=leftover)
    ans, w = gauss(xors, n); t_g = time.perf_counter() - t
    if ans == "unsat":
        cert = check_unsat_certificate(xors, w)
        cert_size = bin(w).count("1")
    else:
        cert = satisfies(F, w); cert_size = None
    return dict(answer=ans, s=time.perf_counter() - t, solve_s=t_g, recover_s=t_rec, xors=len(xors), leftover=0,
                certificate_ok=cert, certificate_xors=cert_size)


# ---------------------------------------------------------------- CaDiCaL in a killable process

def _cad(F, q):
    with Cadical153(bootstrap_with=F) as s:
        ok = s.solve(); st = s.accum_stats()
        q.put(("sat" if ok else "unsat", s.get_model() if ok else None, st.get("conflicts", 0)))


def cadical_timed(F, timeout):
    q = mp.Queue(); p = mp.Process(target=_cad, args=(F, q)); t = time.perf_counter(); p.start()
    p.join(timeout); dt = time.perf_counter() - t
    if p.is_alive():
        p.kill(); p.join(); return dict(answer="TIMEOUT", s=dt)
    ans, model, conf = q.get()
    return dict(answer=ans, s=dt, conflicts=conf,
                witness_ok=(satisfies(F, {l for l in model if l > 0}) if model else None))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, default=6)
    ap.add_argument("--timeout", type=float, default=300)
    ap.add_argument("--seed", type=int, default=20261122)
    a = ap.parse_args()
    rng = random.Random(a.seed); out = open("v4_rows.jsonl", "w"); summary = []
    cad_alive = {True: True, False: True}
    for nv in SIZES:
        for odd in (True, False):
            R = []
            for i in range(a.k):
                n, F = tseitin(nv, rng, odd)
                truth = "unsat" if odd else "sat"                # by construction (parity of total charge)
                g = gauss_path(n, F)
                c = cadical_timed(F, a.timeout) if cad_alive[odd] else dict(answer="SKIPPED", s=None)
                row = dict(vertices=nv, n=n, clauses=len(F), truth=truth, i=i, gauss=g, cadical=c,
                           gauss_correct=(g["answer"] == truth), cadical_correct=(c["answer"] == truth) if c["answer"] in ("sat", "unsat") else None)
                out.write(json.dumps(row) + "\n"); out.flush(); R.append(row)
            cs = [r["cadical"] for r in R]
            to = sum(c["answer"] == "TIMEOUT" for c in cs); done = [c["s"] for c in cs if c["answer"] in ("sat", "unsat")]
            s = dict(vertices=nv, n=R[0]["n"], truth=R[0]["truth"], runs=len(R),
                     gauss_p50=statistics.median(r["gauss"]["s"] for r in R),
                     gauss_correct=sum(r["gauss_correct"] for r in R),
                     gauss_cert_ok=sum(bool(r["gauss"].get("certificate_ok")) for r in R),
                     gauss_declined=sum(r["gauss"]["answer"] == "declined" for r in R),
                     cadical_p50=(sorted(done + [float("inf")] * to)[len(R) // 2] if cs[0]["answer"] != "SKIPPED" and to * 2 < len(R) else None),
                     cadical_timeouts=to if cs[0]["answer"] != "SKIPPED" else "skipped",
                     cadical_wrong=sum(r["cadical_correct"] is False for r in R))
            summary.append(s); print(json.dumps(s), flush=True)
            if cs[0]["answer"] != "SKIPPED" and to == len(R):
                cad_alive[odd] = False
    json.dump(dict(args=vars(a), summary=summary), open("v4_summary.json", "w"), indent=1)


if __name__ == "__main__":
    main()
