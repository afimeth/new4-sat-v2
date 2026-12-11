"""Cheap-T ladder: polynomial, equivalence-preserving canonicalisations of a CNF.

Every level returns an exact key (the whole reduced CNF, not a hash of it), so two formulas
share a key only if their reduced forms are identical. Levels 1-4 keep the variable names and
only apply equivalence-preserving steps, so a cached model is valid for any formula with the
same key. Level 5 adds a variable renaming that is used only when it is fully determined.

Not a SAT algorithm: a perfect polynomial T would decide SAT. These are incomplete on purpose.
"""
from __future__ import annotations

import hashlib

BOTTOM = ("UNSAT",)   # canonical form of a formula refuted by unit propagation


def t1_normalize(clauses):
    out = set()
    for c in clauses:
        s = frozenset(c)
        if not any(-l in s for l in s):
            out.add(s)
    return out


def t2_subsume(F):
    """Drop every clause that has a proper subset in F."""
    if frozenset() in F:
        return {frozenset()}
    by_len = sorted(F, key=len)
    keep = []
    occ = {}
    for c in by_len:
        # candidate subsumers share c's rarest literal... simple version: check kept clauses via one literal index
        cand = set()
        for l in c:
            cand.update(occ.get(l, ()))
        if any(keep[i] < c for i in cand):
            continue
        idx = len(keep)
        keep.append(c)
        if c:
            # index under every literal so a later superset finds it
            for l in c:
                occ.setdefault(l, []).append(idx)
    return set(keep)


def unit_propagate(F, assume=()):
    """Return (conflict, assignment set of literals, reduced clause set) under unit propagation."""
    lits = set()
    queue = list(assume)
    clauses = [set(c) for c in F]
    for c in clauses:
        if len(c) == 1:
            queue.append(next(iter(c)))
        if not c:
            return True, lits, None
    while queue:
        l = queue.pop()
        if -l in lits:
            return True, lits, None
        if l in lits:
            continue
        lits.add(l)
        nxt = []
        for c in clauses:
            if l in c:
                continue
            if -l in c:
                c = c - {-l}
                if not c:
                    return True, lits, None
                if len(c) == 1:
                    queue.append(next(iter(c)))
            nxt.append(c)
        clauses = nxt
    return False, lits, clauses


def t3_units(F):
    """Unit propagation to fixpoint plus failed-literal probing; units are kept as unit clauses."""
    while True:
        conflict, lits, rest = unit_propagate(F)
        if conflict:
            return None
        G = {frozenset([l]) for l in lits} | {frozenset(c) for c in rest}
        G = t2_subsume(G)
        new_unit = None
        variables = sorted({abs(l) for c in G if len(c) > 1 for l in c})
        for v in variables:
            for l in (v, -v):
                if unit_propagate(G, (l,))[0]:
                    new_unit = -l
                    break
            if new_unit:
                break
        if new_unit is None:
            return G
        F = G | {frozenset([new_unit])}


def implied_by_up(F, clause):
    """True if F together with the negation of `clause` is refuted by unit propagation."""
    return unit_propagate(F, tuple(-l for l in clause))[0]


def t4_rup(F, rounds=3):
    """Remove clauses implied by the rest (weakest first), then shorten clauses (vivification)."""
    F = set(F)
    for _ in range(rounds):
        changed = False
        for c in sorted(F, key=lambda c: (-len(c), sorted(c, key=lambda l: (abs(l), l)))):
            if len(c) > 1 and implied_by_up(F - {c}, c):
                F.discard(c)
                changed = True
        for c in sorted(F, key=lambda c: (-len(c), sorted(c, key=lambda l: (abs(l), l)))):
            if len(c) < 2 or c not in F:
                continue
            cur = set(c)
            for l in sorted(c, key=lambda l: (-abs(l), l)):
                shorter = cur - {l}
                if shorter and implied_by_up(F, shorter):
                    cur = shorter
            if len(cur) < len(c):
                F.discard(c)
                F.add(frozenset(cur))
                changed = True
        if not changed:
            break
        G = t3_units(F)
        if G is None:
            return None
        F = G
    return F


def _h(x):
    return hashlib.blake2b(repr(x).encode(), digest_size=8).hexdigest()


def t5_rename(F, n):
    """Variable-renaming canonical form by colour refinement. Returns (clauses, perm) where
    perm[old_var] = new_var, or (None, None) when the refinement leaves variables tied."""
    variables = sorted({abs(l) for c in F for l in c})
    if not variables:
        return frozenset(F), {}
    col = {}
    for v in variables:
        col[v] = "p"
        col[-v] = "n"
    occ = {}
    for c in F:
        for l in c:
            occ.setdefault(l, []).append(c)
    for _ in range(len(variables) + 2):
        ccol = {c: _h(sorted(col[l] for l in c)) for c in F}
        new = {}
        for v in variables:
            for l in (v, -v):
                new[l] = _h((col[l], col[-l], sorted(ccol[c] for c in occ.get(l, ()))))
        if len(set(new.values())) == len(set(col.values())):
            col = new
            break
        col = new
    sig = {v: (col[v], col[-v]) for v in variables}
    if len(set(sig.values())) != len(variables):
        return None, None
    order = sorted(variables, key=lambda v: sig[v])
    perm = {v: i + 1 for i, v in enumerate(order)}
    out = frozenset(frozenset((perm[abs(l)] if l > 0 else -perm[abs(l)]) for l in c) for c in F)
    return out, perm


def canon_key(F):
    if F is None:
        return BOTTOM
    return tuple(sorted(tuple(sorted(c, key=lambda l: (abs(l), l))) for c in F))


LEVELS = ("T1 normalize", "T2 +subsumption", "T3 +units/probing", "T4 +implied-clause removal", "T5 +renaming")


def ladder(n, clauses, upto=5):
    """Yield (level, key, perm) cumulatively up to `upto`. perm is None except for T5."""
    F = t1_normalize(clauses)
    yield 1, ("L1", n, canon_key(F)), None
    if upto < 2:
        return
    F = t2_subsume(F)
    yield 2, ("L2", n, canon_key(F)), None
    if upto < 3:
        return
    F = t3_units(F)
    F3 = F
    yield 3, ("L3", n, canon_key(F)), None
    if upto < 4:
        return
    if F is not None:
        F = t4_rup(F)
    yield 4, ("L4", n, canon_key(F)), None
    if upto < 5:
        return
    if F3 is None:
        yield 5, ("L5", canon_key(None)), {}
        return
    # Rename first (on the T3 form, whose content does not depend on variable order), then run the
    # order-sensitive T4 step on the renamed formula so that it makes the same choices for every renaming.
    G, perm = t5_rename(F3, n)
    if G is None:
        yield 5, ("L5x", n, canon_key(F)), None      # renaming not determined: same as L4, own namespace
        return
    H = t4_rup(G)
    if H is None:
        yield 5, ("L5", canon_key(None)), {}
        return
    H2, perm2 = t5_rename(H, n)
    if H2 is None:
        yield 5, ("L5", len(perm), canon_key(H)), perm
    else:
        full = {v: perm2.get(p, p) for v, p in perm.items()}
        yield 5, ("L5", len(perm), canon_key(H2)), full
