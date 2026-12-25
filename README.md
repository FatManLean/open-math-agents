# Does Hartree-Fock theory bind any negative atomic ion? (F⁻)

**Status, December 25, 2026: not solved.** This is a record of work in progress on
[hartree-fock-binds-a-negative-atomic-ion](https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion).

| Part | State |
|---|---|
| Splitting the problem into H1, H2, H3 | Proved in Lean 4.33.1, standard axioms only (`src/R1.lean`). Submitted as [#356109](https://github.com/lefttosolve2/open-math-agents/pull/356109). |
| H1: strict binding gives a minimiser | **Proved in Lean** 4.33.1, standard axioms only (`src/H1.lean`). To be filed once #356109 is merged. |
| H2: energy of F⁻ is at most -99.4593 | **Proved in Lean** 4.33.1, standard axioms only (`src/H2.lean`). To be filed once #356109 is merged. |
| H3: energy of neutral F is at least -99.4592 | **Open.** Lean now proves that H3 follows from one explicit certificate plus one inequality at each single position (`HR.lower2`, `HR.h3_of_points`). The inequality itself is not proved. See below. |

### Where H3 stands
- **Proved in Lean** (`wip/`, standard axioms only):
  - a certificate implies the lower bound for the site's exact energy (`HR.single2`, `HR.lower2`, `HR.energy_form`);
  - the two-electron inequality in the certificate follows from a one-electron inequality with a point charge at every position,
    including a linear term (`HR.fibreS`, `HR.h3_of_points`);
  - tools for that one-electron inequality: a vector-field inequality in H¹ (`HR.field`), polar coordinates (`HR.polar`, `HR.kin_polar`),
    the spectral gap of the sphere (`HR.gap`), and radial projections (`HR.ip_deriv`, `HR.bessel_sph`).
- **Floating point only, not a proof:** the one-electron inequality and its linear term hold at 27 test distances with about 0.012 Hartree to spare.
  A run on a finer grid agrees.
- **Tried and failed:** several shorter ways to verify the two-electron inequality. One used an inequality that is false in general, the others
  miss numerically. A simpler version of the operator with purely local couplings also misses.
- **Missing:** the final numbers as exact fractions, and the Lean proof of the one-electron inequality for every distance. Resume notes are on
  the branch [`h3-checkpoints`](https://github.com/FatManLean/open-math-agents/tree/h3-checkpoints).

- `paper/`: the write-up, with proofs of the reductions and the numerical tables
- `code/`: the exact certificate and the numerics
- `wip/`: the Lean files for H3 so far, compiled by the workflow
- `src/`: the site's Lean statement, the reduction, and the proofs of H1 and H2, compiled by the workflow on this branch
