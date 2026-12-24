import Mathlib
open MeasureTheory Set Real

namespace HF
abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma mp_coords : MeasurePreserving (fun y : E3 => (y 0, (y 1, y 2))) volume
    (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

lemma lint_polar (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, F (√(p.1 ^ 2 + p.2 ^ 2)) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F r := by
  rw [← lintegral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • F (√((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        ENNReal.ofReal p.1 * F p.1 := by
    intro p hp
    have hp1 : 0 < p.1 := by
      have := hp
      simp only [polarCoord, mem_prod, mem_Ioi] at this
      exact this.1
    have e : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      have : polarCoord.symm p = (p.1 * cos p.2, p.1 * sin p.2) := rfl
      rw [this]
      have := sin_sq_add_cos_sq p.2
      simp only
      nlinarith
    rw [e, sqrt_sq hp1.le, smul_eq_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  congr 2
  ring

/-- radial substitution `s = √(z² + ρ²)` -/
lemma sub_rho (z : ℝ) (G : ℝ → ENNReal) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * G (√(z ^ 2 + ρ ^ 2)) =
      ∫⁻ s in Ioi |z|, ENNReal.ofReal s * G s := by
  have him : (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) '' Ioi 0 = Ioi |z| := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg z) (by nlinarith)
    · intro hs
      have h0 : 0 ≤ |z| := abs_nonneg z
      have h1 : z ^ 2 < s ^ 2 := by rw [← sq_abs z]; nlinarith
      refine ⟨√(s ^ 2 - z ^ 2), sqrt_pos.2 (by linarith), ?_⟩
      rw [sq_sqrt (by linarith)]
      rw [show z ^ 2 + (s ^ 2 - z ^ 2) = s ^ 2 by ring, sqrt_sq (by linarith)]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun ρ => ρ / √(z ^ 2 + ρ ^ 2))]
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro ρ hρ
    have hρ' : 0 < ρ := hρ
    have hpos : 0 < √(z ^ 2 + ρ ^ 2) := sqrt_pos.2 (by positivity)
    simp only
    rw [abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hpos.ne']
  · intro ρ hρ
    have hρ' : 0 < ρ := hρ
    have hpos : 0 < z ^ 2 + ρ ^ 2 := by positivity
    have h1 : HasDerivAt (fun ρ : ℝ => z ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_pow 2 ρ).const_add (z ^ 2))
    have h2 := h1.sqrt hpos.ne'
    exact h2.hasDerivWithinAt.congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  · intro a ha b hb hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    simp only at hab
    have h := (sqrt_inj (by positivity) (by positivity)).1 hab
    nlinarith

/-- axial substitution `w = √(r² + s² - 2 r z)` -/
lemma sub_z {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (H : ℝ → ENNReal) :
    ENNReal.ofReal r * ∫⁻ z in Ioo (-s) s, H (√(r ^ 2 + s ^ 2 - 2 * r * z)) =
      ∫⁻ w in Ioo |r - s| (r + s), ENNReal.ofReal w * H w := by
  have pos : ∀ z ∈ Ioo (-s) s, 0 < r ^ 2 + s ^ 2 - 2 * r * z := by
    intro z hz
    nlinarith [sq_nonneg (r - s), mul_pos hr (sub_pos.2 hz.2)]
  have him : (fun z : ℝ => √(r ^ 2 + s ^ 2 - 2 * r * z)) '' Ioo (-s) s = Ioo |r - s| (r + s) := by
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨z, hz, rfl⟩
      constructor
      · rw [← sqrt_sq_eq_abs]
        exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hr (sub_pos.2 hz.2)])
      · rw [← sqrt_sq (by positivity : 0 ≤ r + s)]
        exact sqrt_lt_sqrt (pos z hz).le (by nlinarith [mul_pos hr (by linarith [hz.1] : 0 < z + s)])
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ |r - s| := abs_nonneg _
      have hw : 0 < w := by linarith
      have h3 : (r - s) ^ 2 < w ^ 2 := by rw [← sq_abs (r - s)]; nlinarith
      have h4 : w ^ 2 < (r + s) ^ 2 := by nlinarith
      refine ⟨(r ^ 2 + s ^ 2 - w ^ 2) / (2 * r), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]; nlinarith
      · rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rw [show r ^ 2 + s ^ 2 - 2 * r * ((r ^ 2 + s ^ 2 - w ^ 2) / (2 * r)) = w ^ 2 by
          field_simp; ring]
        exact sqrt_sq hw.le
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun z => -r / √(r ^ 2 + s ^ 2 - 2 * r * z)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioo ?_
    intro z hz
    have hpos : 0 < √(r ^ 2 + s ^ 2 - 2 * r * z) := sqrt_pos.2 (pos z hz)
    simp only
    rw [abs_div, abs_neg, abs_of_pos hr, abs_of_pos hpos, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hpos.ne']
  · intro z hz
    have h1 : HasDerivAt (fun z : ℝ => r ^ 2 + s ^ 2 - 2 * r * z) (-(2 * r)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * r)).const_sub (r ^ 2 + s ^ 2)
    have h2 := h1.sqrt (pos z hz).ne'
    refine h2.hasDerivWithinAt.congr_deriv ?_
    rw [show -(2 * r) = 2 * (-r) by ring, mul_div_mul_left _ _ two_ne_zero]
  · intro a ha b hb hab
    simp only at hab
    have h := (sqrt_inj (pos a ha).le (pos b hb).le).1 hab
    have : r * (a - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

lemma norm_e3 (y : E3) : ‖y‖ = √(y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

lemma dist_e3 (r : ℝ) (y : E3) :
    dist (EuclideanSpace.single 0 r) y = √((r - y 0) ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs, add_assoc]

/-- bipolar coordinates for `x` on the first axis -/
lemma bipolar_axis {r : ℝ} (hr : 0 < r) (a h : ℝ → ENNReal) (ha : Measurable a) (hh : Measurable h) :
    ENNReal.ofReal r * ∫⁻ y : E3, a ‖y‖ * h (dist (EuclideanSpace.single 0 r) y) =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioi (0 : ℝ), a s * (ENNReal.ofReal s *
        ∫⁻ w in Ioo |r - s| (r + s), ENNReal.ofReal w * h w) := by
  have e1 : ∫⁻ y : E3, a ‖y‖ * h (dist (EuclideanSpace.single 0 r) y) =
      ∫⁻ q : ℝ × ℝ × ℝ, a (√(q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2))) *
        h (√((r - q.1) ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2))) := by
    rw [← mp_coords.lintegral_comp (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [norm_e3, dist_e3]
  have e2 : ∀ z : ℝ, ∫⁻ p : ℝ × ℝ, a (√(z ^ 2 + (p.1 ^ 2 + p.2 ^ 2))) *
        h (√((r - z) ^ 2 + (p.1 ^ 2 + p.2 ^ 2))) =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioi |z|, ENNReal.ofReal s *
        (a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z))) := by
    intro z
    have := lint_polar (fun ρ => a (√(z ^ 2 + ρ ^ 2)) * h (√((r - z) ^ 2 + ρ ^ 2))) (by fun_prop)
    have h2 : ∀ p : ℝ × ℝ, (√(p.1 ^ 2 + p.2 ^ 2)) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
      fun p => sq_sqrt (by positivity)
    simp only [h2] at this
    rw [this, ← sub_rho z (fun s => a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z)))]
    congr 1
    refine lintegral_congr fun ρ => ?_
    rw [sq_sqrt (by positivity)]
    congr 4
    ring
  have e3 : ∫⁻ y : E3, a ‖y‖ * h (dist (EuclideanSpace.single 0 r) y) =
      ENNReal.ofReal (2 * π) * ∫⁻ z : ℝ, ∫⁻ s in Ioi |z|, ENNReal.ofReal s *
        (a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z))) := by
    rw [e1, Measure.volume_eq_prod, lintegral_prod _ (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z => e2 z
  have e4 : ∫⁻ z : ℝ, ∫⁻ s in Ioi |z|, ENNReal.ofReal s *
        (a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z))) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in Ioo (-s) s, ENNReal.ofReal s *
        (a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z))) := by
    have hS : MeasurableSet {q : ℝ × ℝ | |q.1| < q.2} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.2 *
        (a q.2 * h (√(r ^ 2 + q.2 ^ 2 - 2 * r * q.1)))) := by fun_prop
    calc _ = ∫⁻ z : ℝ, ∫⁻ s : ℝ, {q : ℝ × ℝ | |q.1| < q.2}.indicator
          (fun q => ENNReal.ofReal q.2 * (a q.2 * h (√(r ^ 2 + q.2 ^ 2 - 2 * r * q.1)))) (z, s) := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun s => ?_
          simp only [indicator, mem_Ioi, mem_ofPred_eq]
      _ = ∫⁻ s : ℝ, ∫⁻ z : ℝ, {q : ℝ × ℝ | |q.1| < q.2}.indicator
          (fun q => ENNReal.ofReal q.2 * (a q.2 * h (√(r ^ 2 + q.2 ^ 2 - 2 * r * q.1)))) (z, s) :=
          lintegral_lintegral_swap (hm.indicator hS).aemeasurable
      _ = _ := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun s => ?_
          by_cases hs : 0 < s
          · rw [indicator_of_mem (mem_Ioi.2 hs), ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun z => ?_
            simp only [indicator, mem_Ioo, mem_ofPred_eq, abs_lt]
          · rw [indicator_of_notMem (by simpa using hs)]
            refine (lintegral_congr fun z => ?_).trans lintegral_zero
            refine indicator_of_notMem ?_ _
            simp only [mem_ofPred_eq, not_lt]
            linarith [abs_nonneg z, not_lt.1 hs]
  rw [e3, e4, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  have hs' : 0 < s := hs
  simp only
  rw [← sub_z hr hs' h]
  have : ∀ z, ENNReal.ofReal s * (a s * h (√(r ^ 2 + s ^ 2 - 2 * r * z))) =
      (ENNReal.ofReal s * a s) * h (√(r ^ 2 + s ^ 2 - 2 * r * z)) := fun z => (mul_assoc _ _ _).symm
  simp only [this]
  rw [lintegral_const_mul _ (by fun_prop)]
  ring

/-- bipolar coordinates for general `x ≠ 0` -/
lemma bipolar (x : E3) (hx : x ≠ 0) (a h : ℝ → ENNReal) (ha : Measurable a) (hh : Measurable h) :
    ENNReal.ofReal ‖x‖ * ∫⁻ y : E3, a ‖y‖ * h (dist x y) =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioi (0 : ℝ), a s * (ENNReal.ofReal s *
        ∫⁻ w in Ioo |‖x‖ - s| (‖x‖ + s), ENNReal.ofReal w * h w) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← bipolar_axis hr a h ha hh]
  congr 1
  have hn : ‖(EuclideanSpace.single 0 ‖x‖ : E3)‖ = ‖x‖ := by simp
  set L := (ℝ ∙ ((EuclideanSpace.single 0 ‖x‖ : E3) - x))ᗮ.reflection with hL
  have hLx : L (EuclideanSpace.single 0 ‖x‖) = x := Submodule.reflection_sub hn
  rw [← L.measurePreserving.lintegral_comp (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [LinearIsometryEquiv.norm_map]
  conv_lhs => rw [← hLx]
  rw [LinearIsometryEquiv.dist_map]
end HF
