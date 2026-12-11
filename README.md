# new4-sat-v2: SAT scaling experiments (proof of concept)

Status: **proof of concept**. This is an exploratory benchmark harness, not a SAT solver and not a P vs NP claim.

## What it demonstrates

- **Cheap equivalence-preserving reductions (`tladder.py`)**: a ladder of polynomial CNF canonicalisations
  (tautology removal, subsumption, unit propagation, ...) whose exact keys let a cache reuse a model for an
  equivalent formula ("cold" vs "warm" solving).
- **Scaling measurement (`scaling_v2.py`)**: random 3-SAT, pigeonhole and Tseitin families, run fresh (Z3),
  cold (ladder + Z3) and warm (ladder + cache). Every SAT model is checked clause by clause, every answer is
  cross-checked with CaDiCaL, timeouts are treated as right-censored, and exponential vs polynomial fits are reported.
- **Hard family (`scaling_v3_tseitin.py`)**: Tseitin parity formulas on random 3-regular graphs, which are
  exponentially hard for resolution-based CDCL solvers.
- **Structure beats search (`scaling_v4_gauss.py`)**: recovers XOR constraints from the raw CNF, solves them by
  Gaussian elimination over GF(2) and emits a checkable certificate (UNSAT: the XOR subset that sums to 0 = 1;
  SAT: a verified model). It is compared with CaDiCaL on the same instances; CaDiCaL times out on odd-charge
  Tseitin from 100 vertices on (all runs hit the 300 s limit) while the Gauss path stays near 0.1 s at 1000 vertices.

## Run

```sh
python -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python scaling_v2.py --k 4 --timeout 30 --budget-s 600   # writes v2_rows.jsonl, v2_summary.json
.venv/bin/python scaling_v3_tseitin.py --k 4 --timeout 60           # writes v3_*
.venv/bin/python scaling_v4_gauss.py --k 4 --timeout 60             # writes v4_*
```

All options have defaults (`--help`); the defaults are long runs (hours). Output files are written to the
current directory.

## Sample results

`results/` holds the rows (`*_rows.jsonl`), per-size summaries (`*_summary.json`) and console logs (`*_run.log`)
of one full run of each script (seed 20261122).
