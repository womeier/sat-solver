# sat-solver

Implementation of various SAT solving algorithms in Rust,
extracted to and verified in Lean 4 with [hax](https://github.com/hacspec/hax).

| Solver | Algorithm | Specification |
| --- | --- | --- |
| `sat_naive` | backtracking search over `Expr` | [`SatNaive.lean`](proofs/lean/SatSolver/Verification/SatNaive.lean) |
| `sat_dpll` | DPLL on the CNF: unit propagation plus splitting | [`SatDpll.lean`](proofs/lean/SatSolver/Verification/SatDpll.lean) |
| `sat_cdcl` | DPLL plus conflict-driven clause learning | [`SatCdcl.lean`](proofs/lean/SatSolver/Verification/SatCdcl.lean) |

The specification is soundness and completeness for all three solvers;
[`ProofObligations.lean`](proofs/lean/SatSolver/Verification/ProofObligations.lean) is
where the three files above are collected, and [`PrintAxioms.lean`](proofs/lean/SatSolver/PrintAxioms.lean) is where the
per-theorem claims are checked.

`sat_cdcl` has a third answer, `SatResult::Unknown`, which it gives when one of its three
finite resources runs out; its completeness theorem is correspondingly "never answers
`Unsat` for a satisfiable formula" where the other two say "returns a model".

## Benchmarks

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/scaling-dark.svg">
  <img src="docs/scaling.svg" width="780"
       alt="Median solve time per instance against the number of variables, on a logarithmic time axis, over SATLIB uniform random 3-SAT at the phase transition (clause to variable ratio 4.26). Satisfiable sets are drawn solid, unsatisfiable dashed. Each instance had a ten-second budget; a curve stops where fewer than half the set fits in it. cdcl on sat sets runs from 62 µs at 20 variables to 2.45 s at 200, about 4.4 times per 25 variables, and at 225 variables solves only 7/25 in the budget. cdcl on unsat sets runs from 676 µs at 50 variables to 1.09 s at 175, about 4.4 times per 25 variables, and at 200 variables solves only 10/25 in the budget. dpll on sat sets runs from 206 µs at 20 variables to 4.29 s at 125, about 10.7 times per 25 variables, and at 150 variables solves only 7/25 in the budget. dpll on unsat sets runs from 13.0 ms at 50 variables to 1.51 s at 100, about 10.8 times per 25 variables, and at 125 variables solves only 6/25 in the budget. naive manages only the 20-variable sat set, at 104.7 ms, and at 50 variables solves only 0/25 in the budget.">
</picture>

`just satlib` downloads the three 50-variable [SATLIB](https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html)
uniform-random-3-SAT sets into `benchmarks/` and `just satlib-test` runs the solvers over them;
`just satlib-fetch uf100-430 …` adds the larger ones, up to 250 variables.

`just satlib-scaling` re-measures the ladder, writes
[`docs/scaling.csv`](docs/scaling.csv) and redraws both SVGs from it with
[`docs/make_scaling_svg.py`](docs/make_scaling_svg.py) (stdlib only).

## Command line

```
cargo run --release -- FILE.cnf          # or DIMACS on stdin
```

Reads DIMACS CNF, prints `s SATISFIABLE` / `s UNSATISFIABLE` / `s UNKNOWN` with a `v` line
on success, and exits 10 / 20 / 0 as the SAT competitions do. The formula goes to
`solve_cnf` as the `Cnf` the parser built, not as an `Expr` re-encoded back to CNF, so the
answers are inside the hypothesis-free theorems above. A returned model is checked against
the formula before it is printed — the solver is verified, the I/O around it is not.

`--no-limit-checks` skips the clause-length pre-pass. **It voids the verified guarantee
for that run**, and it is not a performance feature: the pre-pass measured within noise of
zero on every SATLIB set (+0.4% on uf20-91, where a whole solve is 24 µs, and negative on
the larger ones). It exists because the choice belongs to whoever is running the solver,
not because there is a reason to make it.

Known limits and planned work live in [`TODO.md`](TODO.md), and the proof effort's
own log in [`PLAN.md`](PLAN.md). Both are agent-generated; each says so at the top.
