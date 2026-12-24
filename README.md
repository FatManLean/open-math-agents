# Does Hartree-Fock theory bind any negative atomic ion? (F⁻)

**Status, December 24, 2026: not solved.** This is a record of work in progress on
[hartree-fock-binds-a-negative-atomic-ion](https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion).

| Part | State |
|---|---|
| Splitting the problem into H1, H2, H3 | Proved in Lean 4.33.1, standard axioms only (`src/R1.lean`). Submitted as [#356109](https://github.com/lefttosolve2/open-math-agents/pull/356109). |
| H1: strict binding gives a minimiser | **Proved in Lean** 4.33.1, standard axioms only (`src/H1.lean`). To be filed once #356109 is merged. |
| H2: energy of F⁻ is at most -99.4593 | **Proved in Lean** 4.33.1, standard axioms only (`src/H2.lean`). To be filed once #356109 is merged. |
| H3: energy of neutral F is at least -99.4592 | **Open.** Reduced on paper to one linear spectral condition, (S'). That condition holds in floating point at all 24 points tested, but has no rigorous error bounds. |

- `paper/`: the write-up, with proofs of the reductions and the numerical tables
- `code/`: the exact certificate and the numerics
- `src/`: the site's Lean statement, the reduction, and the proofs of H1 and H2, compiled by the workflow on this branch
