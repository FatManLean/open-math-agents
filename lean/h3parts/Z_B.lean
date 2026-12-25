import Y_G
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (mul_int sq_int hardy)

/-- overlap with a weight -/
noncomputable def Sw (w : E3 → ℝ) (a b : Hs) : ℂ := ∑ σ, ∫ x, (w x : ℂ) * (conj (vl a x σ) * vl b x σ)

lemma sw_int {w : E3 → ℝ} (mw : Measurable w) {M : ℝ} (bw : ∀ x, |w x| ≤ M) (a b : Hs) (σ : Fin 2) :
    Integrable fun x => (w x : ℂ) * (conj (vl a x σ) * vl b x σ) :=
  (mul_int (mem a σ).1 (mem b σ).1).bdd_mul (c := M) (Complex.measurable_ofReal.comp mw).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Complex.norm_real]; exact bw x)

/-- attraction of `u` to a unit point charge at `y` -/
noncomputable def near (u : Hs) (y : E3) : ℝ := ∫ x, (∑ σ, ‖vl u x σ‖ ^ 2) / dist x y

lemma near_int (u : Hs) (y : E3) : Integrable fun x => (∑ σ, ‖vl u x σ‖ ^ 2) / dist x y := by
  have e : (fun x => (∑ σ, ‖vl u x σ‖ ^ 2) / dist x y) = fun x => ∑ σ, ‖vl u x σ‖ ^ 2 / dist x y := by
    funext x; rw [Finset.sum_div]
  rw [e]
  refine integrable_finsetSum _ fun σ _ => ?_
  have h1 := sq_int (mem u σ).1
  have h2 := (hardy (mem u σ) y).1
  refine (h1.add h2).mono ?_ (Eventually.of_forall fun x => ?_)
  · exact ((mem u σ).1.1.norm.aemeasurable.pow_const 2 |>.div (by fun_prop : Measurable fun x : E3 => dist x y).aemeasurable).aestronglyMeasurable
  · simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), dist_eq_norm]
    rcases (norm_nonneg (x - y)).eq_or_lt with h | h
    · rw [← h]; simp
    · have : ‖vl u x σ‖ ^ 2 / ‖x - y‖ = ‖vl u x σ‖ ^ 2 * (1 / ‖x - y‖) := by ring
      have h3 : ‖vl u x σ‖ ^ 2 + ‖vl u x σ‖ ^ 2 / ‖x - y‖ ^ 2 = ‖vl u x σ‖ ^ 2 * (1 + (1 / ‖x - y‖) ^ 2) := by field_simp
      rw [this, h3]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 / ‖x - y‖ - 1), sq_nonneg (1 / ‖x - y‖)]) (by positivity)

variable {K : Type} [Fintype K]

/-- the slice at `(y, τ)` of the kernel `∑ z_k b_k(x) conj a_k(y)` -/
noncomputable def slice (z : K → ℂ) (b a : K → Hs) (y : E3) (τ : Fin 2) : Hs := ∑ k, (z k * conj (vl (a k) y τ)) • b k

lemma vl_sum {ι : Type} (s : Finset ι) (f : ι → Hs) (x : E3) (σ : Fin 2) : vl (∑ k ∈ s, f k) x σ = ∑ k ∈ s, vl (f k) x σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vl_add, ih]

lemma slice_vl (z : K → ℂ) (b a : K → Hs) (y : E3) (τ : Fin 2) (x : E3) (σ : Fin 2) :
    vl (slice z b a y τ) x σ = ∑ k, z k * conj (vl (a k) y τ) * vl (b k) x σ := by
  unfold slice
  rw [vl_sum]
  exact Finset.sum_congr rfl fun k _ => vl_smul _ _ _ _

lemma slice_form (F : SF Hs) (z : K → ℂ) (b a : K → Hs) (y : E3) (τ : Fin 2) :
    F (slice z b a y τ) (slice z b a y τ) =
      ∑ k, ∑ l, conj (z k) * z l * F (b k) (b l) * (conj (vl (a l) y τ) * vl (a k) y τ) := by
  unfold slice
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k l => conj (z k) * z l * F (b k) (b l) * (conj (vl (a l) y τ) * vl (a k) y τ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- the kernel of the attraction, as a sum of squares -/
lemma slice_win (z : K → ℂ) (b a : K → Hs) (x y : E3) :
    ∑ k, ∑ l, conj (z k) * z l * win (b k) (b l) (a l) (a k) (x, y) =
      ((∑ τ, (∑ σ, ‖vl (slice z b a y τ) x σ‖ ^ 2) / dist x y : ℝ) : ℂ) := by
  have e : ∀ τ σ, ((‖vl (slice z b a y τ) x σ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ l, conj (z k) * z l * ((conj (vl (b k) x σ) * vl (b l) x σ) * (conj (vl (a l) y τ) * vl (a k) y τ)) := fun τ σ => by
    rw [← cmul_self, slice_vl, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [map_mul, Complex.conj_conj]; ring
  rw [← Finset.sum_div, Complex.ofReal_div, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum, e]
  rw [Finset.sum_div]
  simp only [win, pd2, Finset.sum_mul_sum]
  symm
  calc ∑ τ, (∑ σ, ∑ k, ∑ l, conj (z k) * z l * ((conj (vl (b k) x σ) * vl (b l) x σ) * (conj (vl (a l) y τ) * vl (a k) y τ))) / (dist x y : ℂ)
      = ∑ τ, ∑ σ, ∑ k, ∑ l, conj (z k) * z l * ((conj (vl (b k) x σ) * vl (b l) x σ) * (conj (vl (a l) y τ) * vl (a k) y τ) / (dist x y : ℂ)) := by
        simp only [Finset.sum_div, mul_div_assoc]
    _ = ∑ k, ∑ l, ∑ τ, ∑ σ, conj (z k) * z l * ((conj (vl (b k) x σ) * vl (b l) x σ) * (conj (vl (a l) y τ) * vl (a k) y τ) / (dist x y : ℂ)) := by
        rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_div]

/-- **Fibre lemma.**  A one-particle inequality with a point charge at every position gives the two-particle inequality for every kernel. -/
theorem fibre {J : Type} [Fintype J] (c : ℝ) (w : J → E3 → ℝ) (F : J → SF Hs) (mw : ∀ j, Measurable (w j)) {M : ℝ}
    (bw : ∀ j x, |w j x| ≤ M) (pt : ∀ y u, c * near u y ≤ ∑ j, w j y * (F j u u).re) (z : K → ℂ) (b a : K → Hs) :
    c * (∑ k, ∑ l, conj (z k) * z l * Wf (b k) (b l) (a l) (a k)).re ≤
      ∑ j, (∑ k, ∑ l, conj (z k) * z l * F j (b k) (b l) * Sw (w j) (a l) (a k)).re := by
  -- the attraction side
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
  -- the one-particle side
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
  rw [← eL, Complex.ofReal_re, ← eR, ← integral_const_mul]
  refine integral_mono (iL.const_mul c) (integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun j _ => iF j τ) fun y => ?_
  show c * ∑ τ, near (slice z b a y τ) y ≤ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun τ _ => pt y _
end HR
#print axioms HR.fibre
