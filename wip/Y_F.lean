import X_A
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace HR
abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev PP : Measure (E3 × E3) := (volume : Measure E3).prod volume

lemma gauss_id (b : ℝ) (x y u : E3) : Real.exp (-(2 * b) * ‖x - u‖ ^ 2) * Real.exp (-(2 * b) * ‖y - u‖ ^ 2) =
    Real.exp (-b * dist x y ^ 2) * Real.exp (-(4 * b) * ‖u - (2⁻¹ : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h := parallelogram_law_with_norm ℝ (x - u) (y - u)
  have e1 : x - u - (y - u) = x - y := by abel
  have e2 : x - u + (y - u) = (-2 : ℝ) • (u - (2⁻¹ : ℝ) • (x + y)) := by module
  rw [e1, e2, norm_smul] at h
  rw [dist_eq_norm]
  have : ‖(-2 : ℝ)‖ = 2 := by norm_num
  rw [this] at h
  linear_combination b * h

lemma gauss_int {b : ℝ} (hb : 0 < b) (c : E3) : Integrable fun u : E3 => Real.exp (-b * ‖u - c‖ ^ 2) := by
  have h : Integrable fun u : E3 => Real.exp (-b * ‖u‖ ^ 2) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E3) (b := (b : ℂ)) (by simpa using hb) 0 0
    have h2 := this.norm
    refine h2.congr (Eventually.of_forall fun u => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  exact h.comp_sub_right c

lemma gauss_const {b : ℝ} (c : E3) : ∫ u : E3, Real.exp (-b * ‖u - c‖ ^ 2) = ∫ u : E3, Real.exp (-b * ‖u‖ ^ 2) :=
  integral_sub_right_eq_self (fun u : E3 => Real.exp (-b * ‖u‖ ^ 2)) c

lemma gauss_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ u : E3, Real.exp (-b * ‖u‖ ^ 2) := by
  have h : Integrable fun u : E3 => Real.exp (-b * ‖u‖ ^ 2) := by simpa using gauss_int hb 0
  exact integral_exp_pos (f := fun u : E3 => -b * ‖u‖ ^ 2) h

/-- the Gaussian kernel is positive definite -/
lemma gauss_pd {F : E3 → ℂ} (hF : AEStronglyMeasurable F volume) {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun z : E3 × E3 => F z.1 * conj (F z.2) * (Real.exp (-b * dist z.1 z.2 ^ 2) : ℂ)) PP) :
    0 ≤ (∫ z : E3 × E3, F z.1 * conj (F z.2) * (Real.exp (-b * dist z.1 z.2 ^ 2) : ℂ) ∂PP).re := by
  set G := ∫ u : E3, Real.exp (-(4 * b) * ‖u‖ ^ 2) with hG
  have G0 : 0 < G := gauss_pos (by positivity)
  let e : E3 → E3 → ℝ := fun x u => Real.exp (-(2 * b) * ‖x - u‖ ^ 2)
  let H : (E3 × E3) × E3 → ℂ := fun w => F w.1.1 * conj (F w.1.2) * ((e w.1.1 w.2 * e w.1.2 w.2 : ℝ) : ℂ)
  have hH : ∀ z u, H (z, u) = F z.1 * conj (F z.2) * (Real.exp (-b * dist z.1 z.2 ^ 2) : ℂ) *
      ((Real.exp (-(4 * b) * ‖u - (2⁻¹ : ℝ) • (z.1 + z.2)‖ ^ 2) : ℝ) : ℂ) := by
    intro z u
    simp only [H, e]
    rw [gauss_id]; push_cast; ring
  have mH : AEStronglyMeasurable H (PP.prod volume) := by
    have m1 : AEStronglyMeasurable (fun z : E3 × E3 => F z.1 * conj (F z.2)) PP :=
      hF.comp_fst.mul (Complex.continuous_conj.comp_aestronglyMeasurable hF.comp_snd)
    refine m1.comp_fst.mul ?_
    refine Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp ?_)
    simp only [e]; fun_prop
  have gi : ∀ z : E3 × E3, Integrable fun u : E3 => Real.exp (-(4 * b) * ‖u - (2⁻¹ : ℝ) • (z.1 + z.2)‖ ^ 2) := fun z =>
    gauss_int (by positivity) _
  have iH : Integrable H (PP.prod volume) := by
    refine (integrable_prod_iff mH).2 ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · simp only [hH]; exact (gi z).ofReal.const_mul _
    · have : ∀ z : E3 × E3, ∫ u, ‖H (z, u)‖ = ‖F z.1 * conj (F z.2) * (Real.exp (-b * dist z.1 z.2 ^ 2) : ℂ)‖ * G := by
        intro z
        simp only [hH, norm_mul (_ * _ * _)]
        rw [integral_const_mul]
        congr 1
        rw [hG, ← gauss_const ((2⁻¹ : ℝ) • (z.1 + z.2))]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [this]
      exact hi.norm.mul_const G
  have i1 : ∫ w, H w ∂(PP.prod volume) = (∫ z : E3 × E3, F z.1 * conj (F z.2) * (Real.exp (-b * dist z.1 z.2 ^ 2) : ℂ) ∂PP) * (G : ℂ) := by
    rw [integral_prod _ iH, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hH]
    rw [integral_const_mul]
    congr 1
    rw [integral_complex_ofReal, gauss_const]
  have i2 : ∫ w, H w ∂(PP.prod volume) = ((∫ u, Complex.normSq (∫ x, F x * (e x u : ℂ)) : ℝ) : ℂ) := by
    rw [integral_prod_symm _ iH, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    have : ∀ z : E3 × E3, H (z, u) = (fun x => F x * (e x u : ℂ)) z.1 * (fun y => conj (F y * (e y u : ℂ))) z.2 := by
      intro z; simp only [H, map_mul, Complex.conj_ofReal]; push_cast; ring
    simp only [this]
    rw [integral_prod_mul (fun x => F x * (e x u : ℂ)) (fun y => conj (F y * (e y u : ℂ))), integral_conj, Complex.mul_conj]
  have pos : 0 ≤ ∫ u, Complex.normSq (∫ x, F x * (e x u : ℂ)) := integral_nonneg fun _ => Complex.normSq_nonneg _
  have := i1.symm.trans i2
  have h3 := congrArg Complex.re this
  rw [Complex.re_mul_ofReal, Complex.ofReal_re] at h3
  rw [← h3] at pos
  exact nonneg_of_mul_nonneg_left pos G0

lemma inv_gauss {d : ℝ} (hd : 0 < d) : ∫ t in Ioi (0 : ℝ), Real.exp (-(d ^ 2) * t ^ 2) = √Real.pi / 2 * d⁻¹ := by
  rw [integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hd.le]; ring

lemma ae_dist_pos : ∀ᵐ z : E3 × E3 ∂PP, 0 < dist z.1 z.2 := by
  have : ∀ᵐ x : E3, ∀ᵐ y : E3, 0 < dist x y := Eventually.of_forall fun x => by
    have : ∀ᵐ y : E3, y ≠ x := by simp [ae_iff]
    filter_upwards [this] with y hy using dist_pos.2 hy.symm
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (by fun_prop))).2 this

/-- the Coulomb kernel is positive definite -/
theorem coulomb_pd {F : E3 → ℂ} (hF : AEStronglyMeasurable F volume)
    (hi : Integrable (fun z : E3 × E3 => F z.1 * conj (F z.2) / (dist z.1 z.2 : ℂ)) PP) :
    0 ≤ (∫ z : E3 × E3, F z.1 * conj (F z.2) / (dist z.1 z.2 : ℂ) ∂PP).re := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let K : (E3 × E3) × ℝ → ℂ := fun w => F w.1.1 * conj (F w.1.2) * (Real.exp (-(dist w.1.1 w.1.2 ^ 2) * w.2 ^ 2) : ℂ)
  have m1 : AEStronglyMeasurable (fun z : E3 × E3 => F z.1 * conj (F z.2)) PP :=
    hF.comp_fst.mul (Complex.continuous_conj.comp_aestronglyMeasurable hF.comp_snd)
  have mK : AEStronglyMeasurable K (PP.prod ν) := by
    refine m1.comp_fst.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (f := fun w : (E3 × E3) × ℝ => -(dist w.1.1 w.1.2 ^ 2) * w.2 ^ 2) (by fun_prop))
  have gi : ∀ z : E3 × E3, 0 < dist z.1 z.2 → Integrable (fun t : ℝ => Real.exp (-(dist z.1 z.2 ^ 2) * t ^ 2)) ν := fun z hz =>
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have iK : Integrable K (PP.prod ν) := by
    refine (integrable_prod_iff mK).2 ⟨?_, ?_⟩
    · filter_upwards [ae_dist_pos] with z hz
      exact ((gi z hz).ofReal (𝕜 := ℂ)).const_mul (F z.1 * conj (F z.2))
    · refine ((hi.norm).const_mul (√Real.pi / 2)).congr ?_
      filter_upwards [ae_dist_pos] with z hz
      have : ∫ t, ‖K (z, t)‖ ∂ν = ‖F z.1 * conj (F z.2)‖ * (√Real.pi / 2 * (dist z.1 z.2)⁻¹) := by
        rw [← inv_gauss hz, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [K]
        rw [norm_mul (F z.1 * conj (F z.2)), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_eq_mul_inv]; ring
  have i1 : ∫ w, K w ∂(PP.prod ν) = ((√Real.pi / 2 : ℝ) : ℂ) * ∫ z : E3 × E3, F z.1 * conj (F z.2) / (dist z.1 z.2 : ℂ) ∂PP := by
    rw [integral_prod _ iK, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_dist_pos] with z hz
    have : ∫ t, K (z, t) ∂ν = F z.1 * conj (F z.2) * ((√Real.pi / 2 * (dist z.1 z.2)⁻¹ : ℝ) : ℂ) := by
      rw [← inv_gauss hz, ← integral_complex_ofReal, ← integral_const_mul]
    rw [this]; push_cast; ring
  have i2 : 0 ≤ (∫ w, K w ∂(PP.prod ν)).re := by
    rw [integral_prod_symm _ iK]
    have iI : Integrable (fun t => ∫ z, K (z, t) ∂PP) ν := iK.integral_prod_right
    have e1 : (∫ t, ∫ z, K (z, t) ∂PP ∂ν).re = ∫ t, (∫ z, K (z, t) ∂PP).re ∂ν := (integral_re iI).symm
    rw [e1]
    refine integral_nonneg_of_ae ?_
    have s1 : ∀ᵐ t ∂ν, Integrable (fun z => K (z, t)) PP := iK.prod_left_ae
    have s2 : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [s1, s2] with t ht t0
    have e2 : ∀ z : E3 × E3, K (z, t) = F z.1 * conj (F z.2) * (Real.exp (-(t ^ 2) * dist z.1 z.2 ^ 2) : ℂ) := fun z => by
      simp only [K]; congr 3; ring
    simp only [e2] at ht ⊢
    exact gauss_pd hF (by positivity) ht
  rw [i1, Complex.re_ofReal_mul] at i2
  exact nonneg_of_mul_nonneg_right i2 (by positivity)
end HR
#print axioms HR.coulomb_pd
