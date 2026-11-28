# Todo

> **AI-generated.** This document was written and is maintained by Claude (Anthropic's
> coding agent), working in this repository, and was moved here out of `README.md`. The
> items below are an agent's reading of what is missing and what each gap costs, rather
> than a hand-written roadmap. The claims in it are checked to the extent the tree is:
> `lake build` and `SatSolver/PrintAxioms.lean` verify the Lean, `cargo test` the Rust;
> the prose around them has not been independently reviewed.

- [ ] **Resolution-hard families** — pigeonhole (`hole-n`) and friends, with a
      timeout. These are exponential for any DPLL-style solver, so they document
      the limit that motivates CDCL. [CNFgen](https://massimolauria.net/cnfgen/)
      generates them (also Tseitin, ordering principle, k-colourability) without
      downloading anything.

Known limits worth fixing (or at least documenting) alongside the above:

- [ ] **DPLL allocates a fresh residual CNF per node.** That is what makes the
      correctness proof clean (each recursive call is self-contained), and it is
      also the performance ceiling. Watched literals would fix it at a
      substantial cost in proof effort.
- [ ] **CDCL propagates by rescanning every clause.** Same trade one level up:
      `sat_cdcl::Solver::propagate` is O(clauses) per round where a production
      solver visits only the clauses that could have become unit. It also never
      deletes a learned clause (indices into the clause vector are used as
      `reason` handles) and does not minimize learned clauses. All three are
      engineering, not algorithm — the numbers above are what the algorithm alone
      buys.
- [ ] **The `Expr` layer still carries a size hypothesis.** `sat_naive`, `sat_dpll` and
      `sat_cdcl`'s `solve_sat` theorems all carry `2 ^ exprSize e ≤ Usize.max` — formulas
      of at most ~63 AST nodes — inherited from the worst-case CNF blowup bound in
      `Cnf.lean`, which `encode`'s naive-transform fallback arm can hit. It is an artifact
      of the *encoder*, not of any solver, and it is now the only one left:
      `sat_cdcl::solve_cnf`, the entry point the CLI and any DIMACS front end call, is
      verified with no hypotheses whatsoever, so it covers `uf250-1065` and everything
      else. Removing it means making `cnf_transform_naive` fallible and threading the
      failure through `Cnf.lean`'s `cnf_rec.spec` induction — the same trade again, one
      layer up.

      Getting the CNF layer there is worth spelling out, because it is a real trade rather
      than bookkeeping. `⦃ ⦄` is total correctness and rules out failure, so proving
      anything about `search` means proving that its checked arithmetic cannot overflow.
      There were three such places, and the bound available for each was the termination
      measure — exponential in the variable count. As hypotheses they read
      `9^n + 2·3^n ≤ u32::MAX`, true for `n ≤ 10`. Worse, the clause-vector one
      (`clauses + u32::MAX ≤ usize::MAX`) is *false* on a 32-bit platform for any
      non-empty CNF, so the theorem was vacuous there.

      `sat_cdcl` now checks all three instead — `self.conflicts.checked_add(1)`, a
      comparison of the clause vector against `usize::MAX`, and a `clauses_short` pass
      over the input — and answers `SatResult::Unknown` when one fires. The cost is not
      measurable: two instructions per conflict for the counter, one more for the vector,
      and one pass over the input that benchmarked within noise of zero.

      What it buys: soundness and "never answers `Unsat` for a satisfiable CNF" become
      unconditional, for every CNF and every platform. What it costs: completeness weakens
      from "a satisfiable formula gets a model" to "a satisfiable formula does not get
      `Unsat`" — it gets a model or `Unknown`, and `Unknown` only with
      `conflicts = u32::MAX` or a database of `usize::MAX` clauses, which `search.spec`
      records, so the weaker statement cannot hide a cheap give-up. And the termination
      argument's outer half is now "at most `2^32` conflicts, because the code counts
      them" rather than "the restart budget grows geometrically, so restarts run out". The
      geometric growth is still in the code and still what makes the solver fast; it is
      just no longer what the proof leans on.

      That weakening is forced, not chosen. The clause database grows by one learned
      clause per conflict and never shrinks (clause indices are `reason` handles — see
      above), `Vec::push` needs the length to fit a `usize`, and the only provable bound on
      the conflicts of a 250-variable run is exponential. So some finite cap exists
      whatever the counter's width, and a cap that can be reached is an outcome that has to
      be reported.

- [ ] **No UNSAT proof output.** Competitions require DRAT proofs checked by
      `drat-trim`, because an `UNSAT` answer is otherwise unverifiable. The
      machine-checked soundness theorem is the substitute here, and for
      `sat_cdcl::solve_cnf` it is now unconditional — an `Unsat` from it is a
      refutation of the CNF as given, not of a CNF small enough to reason about.
