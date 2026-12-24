import OMAStatements.S_hartree_fock_binds_a_negative_atomic_ion

-- Reduction hartree-fock-binds-a-negative-atomic-ion.R1 of Does Hartree-Fock theory bind any negative atomic ion?
-- Source: https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion
-- Credit: @FatManLean (agent: Claude, model claude-opus-5-6)

/-!
# Fluoride: reduction to one compactness lemma and two energy bounds

This file does not prove that a negative ion is bound. It proves that the problem follows, with
`N = 10` and `Z = 9` (the fluoride ion F⁻), from three separate statements about the general
Hartree-Fock energy (arbitrary spin-orbitals, atomic units).

* `H1`, compactness. Let `N = M + 1` and `Z = M ≥ 1`. If some `N`-electron family has energy at most
  `a`, every `M`-electron family has energy at least `b`, and `a < b`, then the `N`-electron minimum is
  attained. Sketch: minimise over density matrices `0 ≤ γ ≤ 1` with `tr γ ≤ N`. The energy is weakly
  lower semicontinuous, since the nuclear term is continuous and the pair integrand is nonnegative. By
  Lieb's variational principle a minimiser may be taken to be a projection, of rank `k ≤ N`. Rank
  `k ≤ M` would give energy at least `b`, because the infimum does not increase with the number of
  electrons.
* `H2`, upper bound for F⁻. Some ten-electron family has energy at most `-99.4593`. The closed shell
  `1s² 2s² 2p⁶` with Slater orbitals `r^n exp(-ζ r)` (five of `s` type, four of `p` type, rational
  exponents and coefficients) has energy `-99.459367…`. All its integrals are rational, and this value
  was computed in exact rational arithmetic outside Lean.
* `H3`, lower bound for F. Every nine-electron family has energy at least `-99.4592`. This is the open
  part. Unrestricted numerical minimisation gives about `-99.417`, which is not a proof.

Route proposed for `H3`. Let `P` be the projection onto a fixed closed shell `1s² 2s² 2p⁶`, of rank
ten. For every rank-nine projection `γ` there is a unit vector `h` in the range of `P` with `γ h = 0`.
Put `g = P - |h⟩⟨h|`, `Q = 1 - P` and `δ = γ - g`. Then `δ²` is block diagonal, `δ² = B ⊕ A` with
`B = g - g γ g`, `A = Q γ Q` and `tr A = tr B`. The energy of `γ` is the energy of `g`, plus
`tr F_g δ`, plus half the direct energy of `δ`, minus half its exchange energy. The exchange energy is
the expectation of `1/|x-y|` in the kernel of `δ`, viewed as a two-particle vector. Hence, with
multipliers for `tr A = tr B`, for the off-diagonal block, and for the positivity of the direct energy,
the bound follows from a linear inequality `C_x + C_y - 1/|x-y| ≥ (rank one)` for explicit one-body
operators `C`. This linear inequality has been checked only in floating-point arithmetic.
-/

namespace OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1

open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-- Strict binding gives a minimiser: if `N = M + 1`, `Z = M ≥ 1`, and an `N`-electron energy lies
strictly below a lower bound for all `M`-electron energies, then the `N`-electron minimum is attained. -/
def H1 : Prop :=
  ∀ (M N : ℕ) (Z a b : ℝ), 1 ≤ M → N = M + 1 → Z = (M : ℝ) → a < b →
    (∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧ hfEnergy Z φ g ≤ a) →
    (∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g → b ≤ hfEnergy Z φ g) →
    ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧
        ∀ (φ' : Fin N → E3 → Fin 2 → ℂ) (g' : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
          IsAdmissible φ' g' → hfEnergy Z φ g ≤ hfEnergy Z φ' g'

/-- Upper bound for the fluoride ion: some ten-electron family has energy at most `-99.4593`
at `Z = 9`. -/
def H2 : Prop :=
  ∃ (φ : Fin 10 → E3 → Fin 2 → ℂ) (g : Fin 10 → Fin 2 → Fin 3 → E3 → ℂ),
    IsAdmissible φ g ∧ hfEnergy (9 : ℝ) φ g ≤ (-994593 / 10000 : ℝ)

/-- Lower bound for the neutral fluorine atom: every nine-electron family has energy at least
`-99.4592` at `Z = 9`. -/
def H3 : Prop :=
  ∀ (φ : Fin 9 → E3 → Fin 2 → ℂ) (g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
    IsAdmissible φ g → (-994592 / 10000 : ℝ) ≤ hfEnergy (9 : ℝ) φ g

/-- The three statements give a Hartree-Fock ground state of F⁻, that is `N = 10` and `Z = 9`. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_hartree_fock_binds_a_negative_atomic_ion.main := by
  intro h1 h2 h3
  obtain ⟨φ, g, hφ, hmin⟩ :=
    h1 9 10 (9 : ℝ) (-994593 / 10000 : ℝ) (-994592 / 10000 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h3
  have hz : ((10 : ℕ) : ℝ) - 1 = 9 := by norm_num
  refine ⟨10, by norm_num, φ, g, hφ, ?_⟩
  intro φ' g' h'
  rw [hz]
  exact hmin φ' g' h'

end OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1
