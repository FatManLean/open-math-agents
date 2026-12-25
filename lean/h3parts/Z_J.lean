import Z_I
import Z_H
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (Fam)

/-- **A whole-kernel certificate gives the lower bound.** -/
theorem lower2 {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (Z : ℝ) (p : ι → Hs) (core : ι → Prop) [DecidablePred core]
    (op : ∀ i j, Sf (p i) (p j) = if i = j then 1 else 0) {Ve : SF Hs} {C O : Hs → SF Hs} {D μ κ e0 E : ℝ}
    (K : Cert2 Sf (hf Z) Wf p core Ve C O D μ κ e0) (hval : ∃ a, ¬ core a) (hc : Fintype.card ι = M + 1)
    (hE : ∀ v, Val p core v → E ≤ en (hf Z) Wf (Sum.elim (fun _ => 1) fun _ => -1 : ι ⊕ Unit → ℝ) (Sum.elim p fun _ => v) - D / 2 - e0)
    (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ) (hφ : IsAdmissible φ g) : E ≤ hfEnergy Z φ g := by
  have hF : Fam φ g := hφ.1
  obtain ⟨v, hv, h⟩ := single2 (setup Z p core op) K hval (φ := vec hF) (fun i j => hφ.2 i j) (by rw [hc, Fintype.card_fin])
  rw [energy_form hF]
  exact (hE v hv).trans h

lemma Sw_one (a b : Hs) : Sw (fun _ => 1) a b = Sf a b := by
  unfold Sw; rw [Sf_apply]
  exact Finset.sum_congr rfl fun σ _ => integral_congr_ae (Eventually.of_forall fun x => by simp)

lemma Sw_conj (w : E3 → ℝ) (a b : Hs) : conj (Sw w a b) = Sw w b a := by
  unfold Sw
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring)

/-- multiplication by a bounded function, as a form -/
noncomputable def Mw (w : E3 → ℝ) (mw : Measurable w) {M : ℝ} (bw : ∀ x, |w x| ≤ M) : SF Hs :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (Sw w)
    (fun a b c => by
      unfold Sw; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (sw_int mw bw a c σ) (sw_int mw bw b c σ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_add, map_add]; ring))
    (fun r a b => by
      unfold Sw; rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_smul, map_mul]; ring))
    (fun a b c => by
      unfold Sw; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (sw_int mw bw a b σ) (sw_int mw bw a c σ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_add]; ring))
    (fun r a b => by
      unfold Sw; rw [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_smul]; ring))

lemma Mw_apply (w : E3 → ℝ) (mw : Measurable w) {M : ℝ} (bw : ∀ x, |w x| ≤ M) (a b : Hs) : Mw w mw bw a b = Sw w a b := rfl

/-- **The two-particle inequality from one-particle inequalities with a point charge.**
`t j`, `s j` are the factors of an antisymmetric multiplier `∑ (t_j(x) s_j(y) - s_j(x) t_j(y))`. -/
theorem h3_of_points {J I : Type} [Fintype J] [Fintype I] {C : SF Hs} {O : SF Hs} {G : Hs →ₗ[ℂ] Hs}
    (t s : J → E3 → ℝ) (mt : ∀ j, Measurable (t j)) (ms : ∀ j, Measurable (s j)) {M : ℝ} (hM : 1 ≤ M) (bt : ∀ j x, |t j x| ≤ M) (bs : ∀ j x, |s j x| ≤ M)
    (o g : I → Hs) (hs : ∀ f : Hs, (∑ i, Sf (o i) f * Sf f (g i)).re = (O (G f) (f - G f)).re)
    {e : E3 → ℝ} (ie : Integrable e) {e0 : ℝ} (he : 2 * ∫ y, e y ≤ e0)
    (pt : ∀ y τ u, 1 / 2 * near u y ≤ (C u u).re + ∑ j, (s j y * (Sw (t j) u u).re - t j y * (Sw (s j) u u).re) +
      2 * (∑ i, vl (g i) y τ * Sf (o i) u).re + e y)
    (k : ℕ) (ε : Fin k → ℝ) (f : Fin k → Hs) :
    -e0 ≤ csq Sf C ε f + off O G ε f - exc Wf ε f / 2 := by
  -- the data of the fibre lemma
  let w : Unit ⊕ (J ⊕ J) → E3 → ℝ := Sum.elim (fun _ _ => 1) (Sum.elim (fun j x => s j x) fun j x => -t j x)
  let F : Unit ⊕ (J ⊕ J) → SF Hs := Sum.elim (fun _ => C) (Sum.elim (fun j => Mw (t j) (mt j) (bt j)) fun j => Mw (s j) (ms j) (bs j))
  have mw : ∀ j, Measurable (w j) := by
    rintro (_ | j | j)
    · exact measurable_const
    · exact ms j
    · exact (mt j).neg
  have bw : ∀ j x, |w j x| ≤ M := by
    rintro (_ | j | j) x
    · simpa [w] using hM
    · exact bs j x
    · simpa [w] using bt j x
  have h := fibreS (K := Fin k) (1 / 2) w F mw bw o g ie (fun y τ u => by
    refine (pt y τ u).trans (le_of_eq ?_)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, w, F, Sum.elim_inl, Sum.elim_inr, one_mul, Mw_apply, neg_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring) (fun i => (ε i : ℂ)) f f
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, w, F, Sum.elim_inl, Sum.elim_inr, Mw_apply, Complex.conj_ofReal, Sw_one] at h
  -- the multiplier cancels
  have can : ∀ j, (∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (t j) (f a) (f b) * Sw (fun x => s j x) (f b) (f a)).re +
      (∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (s j) (f a) (f b) * Sw (fun x => -t j x) (f b) (f a)).re = 0 := by
    intro j
    have hn : ∀ a b, Sw (fun x => -t j x) a b = -Sw (t j) a b := fun a b => by
      unfold Sw
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
    have e2 : ∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (s j) (f a) (f b) * Sw (fun x => -t j x) (f b) (f a) =
        -∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (t j) (f a) (f b) * Sw (fun x => s j x) (f b) (f a) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hn]; ring
    rw [e2, Complex.neg_re]; ring
  have can' : ∑ j, (∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (t j) (f a) (f b) * Sw (fun x => s j x) (f b) (f a)).re +
      ∑ j, (∑ a, ∑ b, (ε a : ℂ) * ε b * Sw (s j) (f a) (f b) * Sw (fun x => -t j x) (f b) (f a)).re = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ => can j
  -- the three terms
  have e1 : (∑ a, ∑ b, (ε a : ℂ) * ε b * Wf (f a) (f b) (f b) (f a)).re = exc Wf ε f := by
    unfold exc
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have e2 : (∑ a, ∑ b, (ε a : ℂ) * ε b * C (f a) (f b) * Sf (f b) (f a)).re = csq Sf C ε f := by
    unfold csq
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← Complex.ofReal_mul, mul_assoc, Complex.re_ofReal_mul]
  have e3 : 2 * (∑ i, ∑ a, (ε a : ℂ) * Sf (o i) (f a) * Sf (f a) (g i)).re = off O G ε f := by
    unfold off
    rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ i, (ε a : ℂ) * Sf (o i) (f a) * Sf (f a) (g i) = (ε a : ℂ) * ∑ i, Sf (o i) (f a) * Sf (f a) (g i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Complex.re_ofReal_mul, hs]; ring
  rw [e1, e2, e3] at h
  linarith
end HR
#print axioms HR.lower2
#print axioms HR.h3_of_points
