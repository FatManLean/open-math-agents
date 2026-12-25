import Mathlib
open Finset
open scoped ComplexConjugate ComplexOrder

namespace HR
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- a sesquilinear form, conjugate linear in the first slot -/
abbrev SF (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

structure Herm (B : SF V) : Prop where
  symm : ∀ a b, conj (B a b) = B b a

lemma Herm.real {B : SF V} (h : Herm B) (a : V) : ((B a a).re : ℂ) = B a a := Complex.conj_eq_iff_re.1 (h.symm a a)

/-- positive on a set of vectors -/
def Pos (B : SF V) : Prop := ∀ a, 0 ≤ (B a a).re

variable {m : Type*} [Fintype m]

/-- orthogonal projection of `x` on an orthonormal family -/
noncomputable def pr (S : SF V) (e : m → V) (x : V) : V := ∑ i, S (e i) x • e i

lemma S_pr_right {S : SF V} (e : m → V) (x y : V) : S y (pr S e x) = ∑ i, S (e i) x * S y (e i) := by
  unfold pr; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

lemma S_e_pr [DecidableEq m] {S : SF V} {e : m → V} (he : ∀ i j, S (e i) (e j) = if i = j then 1 else 0) (x : V) (i : m) :
    S (e i) (pr S e x) = S (e i) x := by
  rw [S_pr_right]; simp [he]

lemma pr_left {S : SF V} (e : m → V) (x y : V) (B : SF V) : B (pr S e x) y = ∑ i, conj (S (e i) x) * B (e i) y := by
  unfold pr
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- Bessel's inequality -/
lemma bessel [DecidableEq m] {S : SF V} (hS : Herm S) (pS : Pos S) {e : m → V} (he : ∀ i j, S (e i) (e j) = if i = j then 1 else 0) (x : V) :
    ∑ i, ‖S (e i) x‖ ^ 2 ≤ (S x x).re := by
  have h0 := pS (x - pr S e x)
  have h1 : S (pr S e x) x = ((∑ i, ‖S (e i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [pr_left]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h2 : S (pr S e x) (pr S e x) = ((∑ i, ‖S (e i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [pr_left]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [S_e_pr he, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h3 : S x (pr S e x) = ((∑ i, ‖S (e i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hS.symm, h1, Complex.conj_ofReal]
  have h4 : S (x - pr S e x) (x - pr S e x) = S x x - S x (pr S e x) - (S (pr S e x) x - S (pr S e x) (pr S e x)) := by
    rw [map_sub S, LinearMap.sub_apply, map_sub, map_sub]
  rw [h4, h1, h2, h3] at h0
  simp only [sub_self, sub_zero, Complex.sub_re, Complex.ofReal_re] at h0
  linarith

/-- for a positive form `X` on the span of an orthonormal family `e`, compressing by an orthonormal family `φ` lowers the trace -/
lemma trace_compress [DecidableEq m] {S : SF V} (hS : Herm S) (pS : Pos S) {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V}
    (he : ∀ i j, S (e i) (e j) = if i = j then 1 else 0) {φ : m → V} (hφ : ∀ i j, S (φ i) (φ j) = if i = j then 1 else 0)
    {X : SF V} (hX : Herm X) (pX : ∀ c : ι → ℂ, 0 ≤ (X (∑ a, c a • e a) (∑ a, c a • e a)).re) :
    ∑ i, (X (pr S e (φ i)) (pr S e (φ i))).re ≤ ∑ a, (X (e a) (e a)).re := by
  classical
  let G : Matrix ι ι ℂ := Matrix.of fun a b => X (e a) (e b)
  have quad : ∀ c : ι → ℂ, X (∑ a, c a • e a) (∑ a, c a • e a) = star c ⬝ᵥ (G.mulVec c) := by
    intro c
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec,
      Pi.star_apply, G, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [RCLike.star_def]; ring
  have hG : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext a b; simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply]; exact hX.symm _ _
    · intro c
      rw [← quad, Complex.le_def]
      exact ⟨pX c, by rw [← hX.real]; simp⟩
  obtain ⟨n, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hG
  let B : Fin n → ι → ℂ := fun k a => conj (w k a)
  -- `x k` are the vectors with `X = ∑ |x k⟩⟨x k|` on the span
  let x : Fin n → V := fun k => ∑ a, conj (B k a) • e a
  have ent : ∀ a b, X (e a) (e b) = ∑ k, conj (B k a) * B k b := by
    intro a b
    have := congrFun (congrFun hw a) b
    simp only [G, Matrix.of_apply] at this
    rw [this, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [B, Matrix.vecMulVec_apply]
  have Sx : ∀ k b, S (x k) (e b) = B k b := by
    intro k b
    simp only [x, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, he]
    simp
  have q1 : ∀ i, (X (pr S e (φ i)) (pr S e (φ i))).re = ∑ k, ‖S (φ i) (x k)‖ ^ 2 := by
    intro i
    have e1 : X (pr S e (φ i)) (pr S e (φ i)) = ∑ k, conj (S (x k) (φ i)) * S (x k) (φ i) := by
      have e2 : ∀ k, S (x k) (φ i) = ∑ b, B k b * S (e b) (φ i) := by
        intro k
        simp only [x, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_conj]
      rw [pr_left]
      simp only [e2, map_sum, map_mul, Finset.sum_mul_sum]
      have e3 : ∀ a, X (e a) (pr S e (φ i)) = ∑ b, S (e b) (φ i) * ∑ k, conj (B k a) * B k b := by
        intro a; unfold pr; rw [map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, ent]
      simp only [e3, Finset.mul_sum]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      rw [Finset.sum_comm]
      have : ∀ a, ∑ b, ∑ k, conj (S (e a) (φ i)) * (S (e b) (φ i) * (conj (B k a) * B k b)) =
          ∑ k, ∑ b, conj (B k a) * conj (S (e a) (φ i)) * (B k b * S (e b) (φ i)) := by
        intro a; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [this]
      rw [Finset.sum_comm]
    rw [e1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← hS.symm, RCLike.norm_conj]
  have q2 : ∑ a, (X (e a) (e a)).re = ∑ k, (S (x k) (x k)).re := by
    have : ∀ k, S (x k) (x k) = ∑ a, conj (B k a) * B k a := by
      intro k
      have : S (x k) (x k) = S (x k) (∑ a, conj (B k a) • e a) := rfl
      rw [this, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, Sx]
    simp only [this, ent, Complex.re_sum]
    rw [Finset.sum_comm]
  simp only [q1]
  rw [Finset.sum_comm, q2]
  exact Finset.sum_le_sum fun k _ => bessel hS pS hφ (x k)
end HR
#print axioms HR.trace_compress
