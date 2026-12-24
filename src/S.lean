import Mathlib

/-!
# Does Hartree-Fock theory bind any negative atomic ion?

Source: https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion
References supplied in the problem: https://arxiv.org/abs/1206.4932
Credit: weak-gradient and density-matrix encoding adapted from @isturiz's branch
https://github.com/isturiz/open-math-agents/blob/claude/batch-2026-12-24-2/statements/hartree-fock-binds-a-negative-atomic-ion.lean
(desk note #3072171). This revision explicitly delimits every integral and sum in the energy,
and expresses attainment as global minimality rather than relying on the value of a totalized infimum.

For orthonormal `φ₁, …, φ_N ∈ H¹(ℝ³; ℂ²)` let `γ(x, σ; y, τ) = ∑ᵢ φᵢ(x, σ) conj(φᵢ(y, τ))` and
`ρ(x) = ∑_σ γ(x, σ; x, σ)`. The Hartree-Fock energy in the field of a nucleus of charge `Z` is
`ℰ_Z = ∑ᵢ ∫ (½|∇φᵢ|² − Z|φᵢ|²/|x|) + ½ ∬ (ρ(x)ρ(y) − ∑_{σ,τ} |γ(x, σ; y, τ)|²)/|x − y|`. No symmetry
or spin condition is imposed. Problem: prove or disprove that there is an integer `N ≥ 2` such that,
for `Z = N − 1`, the infimum of `ℰ_Z` over all orthonormal families `φ₁, …, φ_N` is attained.

Encoding. Mathlib has no Sobolev spaces, so `H¹` is defined from weak derivatives, from scratch:
`f ∈ H¹` with weak gradient `g = (g₁, g₂, g₃)` when `f` and the `g_α` are in `L²` and
`∫ f ∂_α ψ = −∫ g_α ψ` for every `C¹` test function `ψ` of compact support. Spin-orbitals are
functions `E3 → Fin 2 → ℂ` whose two components are in `H¹`; the energy is computed from their weak
gradients, which are unique almost everywhere, so it does not depend on the choice. All terms are
finite for `H¹` orbitals: the translated Hardy inequality and Cauchy-Schwarz bound
`∫ |f(x)|² / |x-a| dx` uniformly in `a`. The direct integral is therefore finite, and
pointwise Cauchy-Schwarz bounds the exchange numerator by the direct numerator.
The values of the reciprocal at the nucleus and on the diagonal do not affect the integrals
(these are null sets). The differences and factors in the energy are deliberately parenthesized.
-/

namespace OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `g` is a weak gradient of `f`: `∫ f ∂_α ψ = −∫ g_α ψ` for every `C¹` test function `ψ` of
compact support. -/
def IsWeakGradient (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  ∀ ψ : E3 → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ α : Fin 3,
    (∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) = -(∫ x, g α x * ψ x)

/-- `f ∈ H¹(ℝ³)` with weak gradient `g`. -/
def IsH1 (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  MeasureTheory.MemLp f 2 ∧ (∀ α, MeasureTheory.MemLp (g α) 2) ∧ IsWeakGradient f g

/-- Orthonormal spin-orbitals `φᵢ ∈ H¹(ℝ³; ℂ²)` with weak gradients `gᵢ`. -/
def IsAdmissible {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) :
    Prop :=
  (∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)) ∧
    ∀ i j, (∑ σ, (∫ x, starRingEnd ℂ (φ i x σ) * φ j x σ)) =
      (if i = j then 1 else 0)

/-- The one-body density matrix `γ(x, σ; y, τ) = ∑ᵢ φᵢ(x, σ) conj(φᵢ(y, τ))`. -/
noncomputable def densityMatrix {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) (σ : Fin 2) (y : E3)
    (τ : Fin 2) : ℂ :=
  ∑ i, φ i x σ * starRingEnd ℂ (φ i y τ)

/-- The density `ρ(x) = ∑ᵢ ∑_σ |φᵢ(x, σ)|²`. -/
noncomputable def density {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) : ℝ :=
  ∑ i, ∑ σ, ‖φ i x σ‖ ^ 2

/-- The Hartree-Fock energy `ℰ_Z`, the kinetic energy computed from the weak gradients. -/
noncomputable def hfEnergy {N : ℕ} (Z : ℝ) (φ : Fin N → E3 → Fin 2 → ℂ)
    (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : ℝ :=
  (∑ i, ∑ σ, (∫ x, ((∑ α, ‖g i σ α x‖ ^ 2) / 2 -
    Z / ‖x‖ * ‖φ i x σ‖ ^ 2))) +
    (1 / 2) * (∫ x, (∫ y,
      (density φ x * density φ y - (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y))

/-- The infimum of `ℰ_Z` over orthonormal families of `N` spin-orbitals. -/
noncomputable def hfGroundEnergy (N : ℕ) (Z : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
    IsAdmissible φ g ∧ hfEnergy Z φ g = e}

/-- Some singly charged negative ion has a Hartree-Fock ground state: for some `N ≥ 2` the
infimum of `ℰ_{N−1}` over orthonormal families of `N` spin-orbitals is attained. -/
theorem main :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible φ g ∧
        ∀ (φ' : Fin N → E3 → Fin 2 → ℂ) (g' : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
          IsAdmissible φ' g' → hfEnergy ((N : ℝ) - 1) φ g ≤ hfEnergy ((N : ℝ) - 1) φ' g' := by
  sorry

end OMA.S_hartree_fock_binds_a_negative_atomic_ion
