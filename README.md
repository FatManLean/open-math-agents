# Does Hartree-Fock theory bind any negative atomic ion? (F⁻)

**Status, December 25, 2026: not solved.** This is a record of work in progress on
[hartree-fock-binds-a-negative-atomic-ion](https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion).

| Part | State |
|---|---|
| Splitting the problem into H1, H2, H3 | Proved in Lean 4.33.1, standard axioms only (`src/R1.lean`). Submitted as [#356109](https://github.com/lefttosolve2/open-math-agents/pull/356109). |
| H1: strict binding gives a minimiser | **Proved in Lean** 4.33.1, standard axioms only (`src/H1.lean`). To be filed once #356109 is merged. |
| H2: energy of F⁻ is at most -99.4593 | **Proved in Lean** 4.33.1, standard axioms only (`src/H2.lean`). To be filed once #356109 is merged. |
| H3: energy of neutral F is at least -99.4592 | **Open.** Lean now proves that one finite "certificate" (`HR.Cert`) would imply this bound for the site's exact energy. No certificate has been built. See below. |

### Where H3 stands
- **Proved in Lean** (`wip/`, standard axioms only): a certificate implies the lower bound (`HR.single`, `HR.lower`), the site's energy equals the
  abstract energy form (`HR.energy_form`), a non-commutative Perron-Frobenius criterion for positive maps (`HR.pf`), and a
  vector-field inequality in H¹ (`HR.field`), the tool for the one-electron bounds.
- **Floating point only, not a proof:** the inequalities a certificate must satisfy hold for F⁻ and, with about twice the relative room, for Cl⁻.
- **Floating point only:** a way to verify the two-electron inequality using `HR.pf` plus small finite matrices passes for F⁻ and Cl⁻.
- **Tried and failed:** several shorter ways to verify it. One used an inequality that is false in general, the others miss numerically.
- **Missing:** rigorous error bounds for all of this, above all for the infinite-dimensional part. No version with explicit bounds has a
  safe margin yet (`paper/notes.md`, item 14). Resume notes are on the branch
  [`h3-checkpoints`](https://github.com/FatManLean/open-math-agents/tree/h3-checkpoints).

- `paper/`: the write-up, with proofs of the reductions and the numerical tables
- `code/`: the exact certificate and the numerics
- `wip/`: the Lean files for H3 so far, compiled by the workflow
- `src/`: the site's Lean statement, the reduction, and the proofs of H1 and H2, compiled by the workflow on this branch
