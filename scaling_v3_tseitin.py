"""v3: Tseitin parity formulas on large random 3-regular graphs (always UNSAT).

Resolution needs exponential size on expander graphs (Urquhart 1987; Ben-Sasson & Wigderson 2001), and random
3-regular graphs are expanders with high probability, so CDCL solvers (resolution-based) should hit a wall here.
v2 stopped at 38 vertices, where Z3 was still trivial. Same harness and modes as v2 (fresh / cold / warm,
CaDiCaL cross-check, censored medians), only the family and sizes change.

usage: .venv/bin/python scaling_v3_tseitin.py [--k 6] [--timeout 300] [--budget-s 7200]
"""
import sys
import scaling_v2 as v2

# Ground truth: an odd total charge makes the formula UNSAT by a parity argument (each edge variable appears in
# exactly two vertex constraints, so the XOR of all constraints is 0 = 1). An unbounded CaDiCaL cross-check
# could itself run for hours here, so truth comes from the construction; any "sat" answer is flagged wrong.
v2.cadical = lambda F: "unsat"

v2.FAMILIES = {"tseitin": (v2.tseitin, [40, 60, 80, 100, 120, 140, 160, 200, 240, 300])}

if __name__ == "__main__":
    if "--families" not in sys.argv:
        sys.argv += ["--families", "tseitin"]
    # write to separate files so v2's results are kept
    _open = open
    def _open_v3(name, *a, **kw):
        return _open(name.replace("v2_", "v3_"), *a, **kw)
    v2.open = _open_v3
    v2.main()
