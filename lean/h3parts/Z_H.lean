import Z_B
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (mul_int sq_int hardy)
variable {K : Type} [Fintype K]

lemma slice_lin (z : K → ℂ) (b a : K → Hs) (y : E3) (τ : Fin 2) (o : Hs) :
    Sf o (slice z b a y τ) = ∑ k, z k * Sf o (b k) * conj (vl (a k) y τ) := by
  unfold slice
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; ring

/-- **Fibre lemma with a linear term.** -/
theorem fibreS {J I : Type} [Fintype J] [Fintype I] (c : ℝ) (w : J → E3 → ℝ) (F : J → SF Hs) (mw : ∀ j, Measurable (w j)) {M : ℝ}
    (bw : ∀ j x, |w j x| ≤ M) (o g : I → Hs) {e : E3 → ℝ} (ie : Integrable e)
    (pt : ∀ y τ u, c * near u y ≤ ∑ j, w j y * (F j u u).re + 2 * (∑ i, vl (g i) y τ * Sf (o i) u).re + e y)
    (z : K → ℂ) (b a : K → Hs) :
    c * (∑ k, ∑ l, conj (z k) * z l * Wf (b k) (b l) (a l) (a k)).re ≤
      ∑ j, (∑ k, ∑ l, conj (z k) * z l * F j (b k) (b l) * Sw (w j) (a l) (a k)).re +
        2 * (∑ i, ∑ k, z k * Sf (o i) (b k) * Sf (a k) (g i)).re + 2 * ∫ y, e y := by
  have iw : ∀ k l, Integrable (fun p : E3 × E3 => conj (z k) * z l * win (b k) (b l) (a l) (a k) p) PP := fun k l => (win_int _ _ _ _).const_mul _
  have iG : Integrable (fun p : E3 × E3 => ∑ k, ∑ l, conj (z k) * z l * win (b k) (b l) (a l) (a k) p) PP :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => iw k l
  have eL : ((∫ y, ∑ τ, near (slice z b a y τ) y : ℝ) : ℂ) = ∑ k, ∑ l, conj (z k) * z l * Wf (b k) (b l) (a l) (a k) := by
    have e1 : ∑ k, ∑ l, conj (z k) * z l * Wf (b k) (b l) (a l) (a k) = ∫ p, ∑ k, ∑ l, conj (z k) * z l * win (b k) (b l) (a l) (a k) p ∂PP := by
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => iw k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => iw k l]
      exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm
    rw [e1, integral_prod_symm _ iG, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [slice_win]
    rw [integral_complex_ofReal, integral_finsetSum _ fun τ _ => near_int _ _]
    rfl
  have iL : Integrable fun y => ∑ τ, near (slice z b a y τ) y := by
    have h := iG.integral_prod_right
    simp only [slice_win] at h
    have : (fun y => ∫ x, ((∑ τ, (∑ σ, ‖vl (slice z b a y τ) x σ‖ ^ 2) / dist x y : ℝ) : ℂ)) = fun y => ((∑ τ, near (slice z b a y τ) y : ℝ) : ℂ) := by
      funext y
      rw [integral_complex_ofReal, integral_finsetSum _ fun τ _ => near_int _ _]
      rfl
    rw [this] at h
    simpa using h.re
  have iS : ∀ j k l τ, Integrable fun y => conj (z k) * z l * F j (b k) (b l) * ((w j y : ℂ) * (conj (vl (a l) y τ) * vl (a k) y τ)) :=
    fun j k l τ => (sw_int (mw j) (bw j) _ _ _).const_mul _
  have eF : ∀ j y τ, ((w j y * (F j (slice z b a y τ) (slice z b a y τ)).re : ℝ)) =
      (∑ k, ∑ l, conj (z k) * z l * F j (b k) (b l) * ((w j y : ℂ) * (conj (vl (a l) y τ) * vl (a k) y τ))).re := fun j y τ => by
    rw [← Complex.re_ofReal_mul, slice_form, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have iF : ∀ j τ, Integrable fun y => w j y * (F j (slice z b a y τ) (slice z b a y τ)).re := fun j τ => by
    simp only [eF]
    exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => iS j k l τ).re
  have eR : ∫ y, ∑ τ, ∑ j, w j y * (F j (slice z b a y τ) (slice z b a y τ)).re =
      ∑ j, (∑ k, ∑ l, conj (z k) * z l * F j (b k) (b l) * Sw (w j) (a l) (a k)).re := by
    rw [integral_finsetSum _ fun τ _ => integrable_finsetSum _ fun j _ => iF j τ]
    simp only [integral_finsetSum _ fun j _ => iF j _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ τ, ∫ y, w j y * (F j (slice z b a y τ) (slice z b a y τ)).re =
        (∑ k, ∑ l, conj (z k) * z l * F j (b k) (b l) * ∫ y, (w j y : ℂ) * (conj (vl (a l) y τ) * vl (a k) y τ)).re := fun τ => by
      simp only [eF]
      have h := integral_re (𝕜 := ℂ) (integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun l _ => iS j k l τ)
      simp only [RCLike.re_to_complex] at h
      rw [h, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => iS j k l τ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => iS j k l τ]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    simp only [this]
    rw [← Complex.re_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Sw, Finset.mul_sum]
  -- the linear term
  have iT : ∀ i k τ, Integrable fun y => z k * Sf (o i) (b k) * (conj (vl (a k) y τ) * vl (g i) y τ) := fun i k τ =>
    (mul_int (mem (a k) τ).1 (mem (g i) τ).1).const_mul _
  have eT : ∀ y τ, ∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ) = ∑ i, ∑ k, z k * Sf (o i) (b k) * (conj (vl (a k) y τ) * vl (g i) y τ) :=
    fun y τ => Finset.sum_congr rfl fun i _ => by
      rw [slice_lin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have iTs : ∀ τ, Integrable fun y => ∑ i, ∑ k, z k * Sf (o i) (b k) * (conj (vl (a k) y τ) * vl (g i) y τ) := fun τ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iT i k τ
  have iTr : ∀ τ, Integrable fun y => 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re := fun τ => by
    simp only [eT]
    exact (iTs τ).re.const_mul 2
  have eTT : ∫ y, ∑ τ, 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re = 2 * (∑ i, ∑ k, z k * Sf (o i) (b k) * Sf (a k) (g i)).re := by
    rw [integral_finsetSum _ fun τ _ => iTr τ]
    have h1 : ∀ τ, ∫ y, 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re =
        2 * (∑ i, ∑ k, z k * Sf (o i) (b k) * ∫ y, conj (vl (a k) y τ) * vl (g i) y τ).re := fun τ => by
      rw [integral_const_mul]
      simp only [eT]
      have h := integral_re (𝕜 := ℂ) (iTs τ)
      simp only [RCLike.re_to_complex] at h
      rw [h, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iT i k τ]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => iT i k τ]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    simp only [h1]
    rw [← Finset.mul_sum, ← Complex.re_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Sf_apply (a k) (g i), Finset.mul_sum]
  have iA : Integrable fun y => ∑ τ, ∑ j, w j y * (F j (slice z b a y τ) (slice z b a y τ)).re :=
    integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun j _ => iF j τ
  have iB : Integrable fun y => ∑ τ, 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re := integrable_finsetSum _ fun τ _ => iTr τ
  have iAB : Integrable fun y => ∑ τ, ∑ j, w j y * (F j (slice z b a y τ) (slice z b a y τ)).re + ∑ τ, 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re :=
    iA.add iB
  have ie2 : Integrable fun y => 2 * e y := ie.const_mul 2
  rw [← eL, Complex.ofReal_re, ← eR, ← eTT, ← integral_const_mul, ← integral_const_mul, ← integral_add iA iB, ← integral_add iAB ie2]
  refine integral_mono (iL.const_mul c) (iAB.add ie2) fun y => ?_
  show c * ∑ τ, near (slice z b a y τ) y ≤ (∑ τ, ∑ j, w j y * (F j (slice z b a y τ) (slice z b a y τ)).re + ∑ τ, 2 * (∑ i, vl (g i) y τ * Sf (o i) (slice z b a y τ)).re) + 2 * e y
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h2 : (2 : ℝ) * e y = ∑ _τ : Fin 2, e y := by rw [Fin.sum_univ_two]; ring
  rw [h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun τ _ => pt y τ _
end HR
#print axioms HR.fibreS
