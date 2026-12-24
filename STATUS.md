# bicyclic-graph-maximal-energy: Lean status (Dec 24, 2026)

The problem was closed on Left to Solve on Dec 24, 2026 by another contributor's full proof (lefttosolve2/open-math-agents #355222). Reductions and step proofs for it are no longer accepted, so nothing here is going to be submitted.

| File | State |
|---|---|
| `done/R1.lean` | Reduction R1 with the project's statement inlined. Compiles; standard axioms only. Submitted as #354494 before #355222 was merged; not merged. |
| `proof/bicyclic-graph-maximal-energy.R1.H3.lean` | Full proof of step H3 (two different odd cycles, n even). Compiles against R1 on Lean 4.33.1; axioms propext, Classical.choice, Quot.sound. Not submitted. |
| `done/Core.lean` | The same proof without the final link to the project's statement. |
| `done/BicyclicBounds.lean` | One-variable inequalities used in H3. Compiles. |

Steps H1, H2 and H4 of R1 were not formalized here.
