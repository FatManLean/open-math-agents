import Mathlib
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace HR
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A real-linear map on matrices that is symmetric for the trace pairing and maps positive matrices to positive matrices. -/
structure PosMap (Φ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) : Prop where
  symm : ∀ A B : Matrix n n ℂ, A.IsHermitian → B.IsHermitian → ((A * Φ B).trace).re = ((B * Φ A).trace).re
  pos : ∀ A : Matrix n n ℂ, A.PosSemidef → (Φ A).PosSemidef

/-- the quadratic form `2 tr C δ² - tr δ Φ(δ)` as a bilinear form -/
noncomputable def qf (C : Matrix n n ℂ) (Φ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) (A B : Matrix n n ℂ) : ℝ :=
  ((C * (A * B + B * A)).trace).re - ((A * Φ B).trace).re

lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  obtain ⟨X, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hA
  have h := (hB.mul_mul_conjTranspose_same X).trace_nonneg
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.mul_assoc] at h
  have := (Complex.le_def.1 h).1
  rw [Matrix.trace_mul_comm Xᴴ, ] at *
  simpa [Matrix.mul_assoc] using this

/-- a positive definite matrix pairs strictly with a nonzero positive matrix -/
lemma trace_mul_pos {G A : Matrix n n ℂ} (hG : G.PosDef) (hA : A.PosSemidef) (h0 : A ≠ 0) : 0 < ((A * G).trace).re := by
  obtain ⟨X, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hA
  have hX : X ≠ 0 := fun h => h0 (by simp [h])
  have e : ((Xᴴ * X * G).trace).re = ((X * G * Xᴴ).trace).re := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e, Matrix.trace, Complex.re_sum]
  have nn : ∀ i, 0 ≤ ((X * G * Xᴴ) i i).re := fun i => by
    have := (hG.posSemidef.mul_mul_conjTranspose_same X).diag_nonneg (i := i)
    exact (Complex.le_def.1 this).1
  refine Finset.sum_pos' (fun i _ => nn i) ?_
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra h; push_neg at h; exact hX (funext h)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have hv : star (X i) ≠ 0 := fun h => hi (by simpa using congrArg star h)
  have := hG.dotProduct_mulVec_pos hv
  have e2 : (X * G * Xᴴ) i i = star (star (X i)) ⬝ᵥ (G *ᵥ star (X i)) := by
    rw [star_star, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply]
  rw [e2]
  exact (Complex.lt_def.1 this).1
end HR
#print axioms HR.trace_mul_pos
