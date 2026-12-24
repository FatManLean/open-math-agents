# bicyclic-graph-maximal-energy: Lean status

Every file here is compiled by `.github/workflows/lean.yml` on Lean 4.33.1 with the project's pinned Mathlib. Push to `lean-check`, then read the job log.

| File | State |
|---|---|
| `done/R1.lean` | Reduction R1 with the project's statement inlined. Compiles; standard axioms only. The submission copy is on branch `oma/bicyclic-graph-maximal-energy.R1`. |
| `done/BicyclicBounds.lean` | The 23 one-variable inequalities for step H3. Compiles. |
| `lean/Core.lean` | Pendant recursion `D_pendant`, tree removal `prune`, link to the characteristic polynomial `norm_charpoly_eq`. Compiles, no `sorry`. |

## Step H3 (two odd cycles, n even): what is left
1. Every vertex set `S` spans at most `|S| + 1` edges.
2. By `prune`, only sets with `IsCore` matter: single cycles, two disjoint cycles, dumbbells, figure eights, theta graphs. Classify them and get the parity from the two odd cycles.
3. Closed forms of `D` for these cores, by eliminating paths.
4. The lower bound for `P n`, n even: `(1+q)^3 |D| = Y^n (1+q^3)^2 (N1^2 + q^(n-9) N2^2)`, `N1 = 1+2q+q^3`, `N2 = 1+2q^2+q^3`, `q = Y^-2`.
5. The theta-graph rows, finished with `BicyclicBounds.lean`.

## Other steps
H4 (n odd) also needs eleven certified integral bounds. H1 and H2 are published results with no Lean proof yet.

A step can only be submitted after R1 is merged into the project's main branch.
