import Mathlib
import W_A
import W_B
open MeasureTheory Set Real
open scoped Nat

namespace HF

lemma lint_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ∫⁻ w in Ioo a b, ENNReal.ofReal (w ^ n) = ENNReal.ofReal ((b ^ (n + 1) - a ^ (n + 1)) / (n + 1)) := by
  rw [← integral_pow, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_pow n).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have : 0 < r := lt_of_le_of_lt ha hr.1
    simp only [Pi.zero_apply]
    positivity

/-- radial functions in lower Lebesgue form -/
lemma lint_radial (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ x : E3, G ‖x‖ = ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * G r := by
  have hx : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by
    intro h
    have := congrArg norm h
    simp at this
  have h := bipolar _ hx G (fun _ => 1) hG measurable_const
  have n1 : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  rw [n1] at h
  simp only [mul_one, ENNReal.ofReal_one, one_mul] at h
  rw [h, show (4 * π : ℝ) = (2 * π) * 2 by ring, ENNReal.ofReal_mul (p := 2 * π) (by positivity), mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  have hs' : (0 : ℝ) < s := hs
  have hab : |1 - s| ≤ 1 + s := abs_le.2 ⟨by linarith, by linarith⟩
  have := lint_pow (abs_nonneg _) hab 1
  simp only [pow_one] at this
  simp only
  rw [this, ← ENNReal.ofReal_mul hs'.le, ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, mul_comm]
  congr 2
  rw [sq_abs]
  push_cast
  ring

/-- the angular kernel -/
noncomputable def K (m : ℕ) (r s : ℝ) : ℝ := ((r + s) ^ (2 * m + 1) - |r - s| ^ (2 * m + 1)) / (2 * m + 1)
noncomputable def P (m : ℕ) (r s : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (m + 1), 2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) *
    (r ^ (2 * (m - q)) * s ^ (2 * q + 1))

lemma K_eq {m : ℕ} (hm : m ≤ 2) {r s : ℝ} (h : s ≤ r) : K m r s = P m r s := by
  unfold K P
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> ring

lemma K_symm (m : ℕ) (r s : ℝ) : K m r s = K m s r := by
  unfold K
  rw [abs_sub_comm, add_comm r s]

lemma K_meas (m : ℕ) : Measurable (fun p : ℝ × ℝ => K m p.1 p.2) := by
  unfold K; fun_prop

lemma swap_tri (F : ℝ → ℝ → ENNReal) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 r, F r s = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi s, F r s := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  set I : ℝ → ℝ → ENNReal := fun r s => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (Function.uncurry F) (r, s)
  have hI : Measurable (Function.uncurry I) := hF.indicator hS
  have e1 : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 r, F r s = ∫⁻ r, ∫⁻ s, I r s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      simp only [I, indicator, mem_Ioo, mem_ofPred_eq, Function.uncurry]
      split_ifs <;> rfl
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      have : ∀ s, I r s = 0 := by
        intro s
        simp only [I, indicator, mem_ofPred_eq]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hr (h1.trans h2)
      simp only [this, lintegral_zero]
  have e2 : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi s, F r s = ∫⁻ s, ∫⁻ r, I r s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r => ?_
      simp only [I, indicator, mem_Ioi, mem_ofPred_eq, Function.uncurry, hs, true_and]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
      have : ∀ r, I r s = 0 := by
        intro r
        simp only [I, indicator, mem_ofPred_eq]
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hs h1
      simp only [this, lintegral_zero]
  rw [e1, e2, lintegral_lintegral_swap hI.aemeasurable]

/-- one side of the double radial integral -/
lemma side (i j m : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi s, ENNReal.ofReal
        ((r ^ (i + 1) * exp (-(α : ℝ) * r)) * (s ^ (j + 1) * exp (-(β : ℝ) * s)) * P m r s) =
      ENNReal.ofReal (∑ q ∈ Finset.range (m + 1), 2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) *
        (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β : ℝ)) := by
  have c0 : ∀ q : ℕ, (0 : ℝ) ≤ 2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) := fun q => by positivity
  have e : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ r in Ioi s, ENNReal.ofReal
        ((r ^ (i + 1) * exp (-(α : ℝ) * r)) * (s ^ (j + 1) * exp (-(β : ℝ) * s)) * P m r s) =
      ∑ q ∈ Finset.range (m + 1), ENNReal.ofReal (2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ)) *
        ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (i + 1 + 2 * (m - q)) * exp (-(α : ℝ) * r)) *
          ENNReal.ofReal (s ^ (j + 2 + 2 * q) * exp (-(β : ℝ) * s)) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_finsetSum _ (fun q _ => by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    have hr' : (0 : ℝ) < r := lt_trans hs' hr
    simp only
    have e2 : ∀ q ∈ Finset.range (m + 1), ENNReal.ofReal (2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ)) *
        (ENNReal.ofReal (r ^ (i + 1 + 2 * (m - q)) * exp (-(α : ℝ) * r)) *
          ENNReal.ofReal (s ^ (j + 2 + 2 * q) * exp (-(β : ℝ) * s))) =
        ENNReal.ofReal (2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) *
          ((r ^ (i + 1 + 2 * (m - q)) * exp (-(α : ℝ) * r)) * (s ^ (j + 2 + 2 * q) * exp (-(β : ℝ) * s)))) := by
      intro q _
      rw [ENNReal.ofReal_mul (c0 q)]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [Finset.sum_congr rfl e2, ← ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg (c0 q) (by positivity))]
    congr 1
    unfold P
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pow_add r (i + 1), show j + 2 + 2 * q = (j + 1) + (2 * q + 1) by ring, pow_add s (j + 1)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_finsetSum' _ ?_]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg (c0 q) (by exact_mod_cast T_nonneg _ _ hα hβ))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, T_lint _ _ hα hβ, ENNReal.ofReal_mul (c0 q)]
  · intro q _
    refine AEMeasurable.const_mul ?_ _
    have hα' : (0 : ℝ) < α := by exact_mod_cast hα
    refine AEMeasurable.congr (f := fun s => ENNReal.ofReal (U (i + 1 + 2 * (m - q)) α s) *
      ENNReal.ofReal (s ^ (j + 2 + 2 * q) * exp (-(β : ℝ) * s))) ?_ ?_
    · unfold U; fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have hs' : (0 : ℝ) < s := hs
      simp only
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_pow_exp _ hα').mono_set (Ioi_subset_Ioi hs'.le)) ?_, int_Ioi_pow_exp _ hα' hs'.le]
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
      have : (0 : ℝ) < r := lt_trans hs' hr
      simp only [Pi.zero_apply]
      positivity

def d (i : ℕ) (α : ℚ) (j : ℕ) (β : ℚ) (m : ℕ) : ℚ :=
  2 / (2 * m + 1) * ((List.range (m + 1)).map fun q => ((2 * m + 1).choose (2 * q + 1) : ℚ) *
    (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β + T (j + 1 + 2 * (m - q)) β (i + 2 + 2 * q) α)).sum

lemma d_eq (i j m : ℕ) (α β : ℚ) : (d i α j β m : ℝ) =
    (∑ q ∈ Finset.range (m + 1), 2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) *
        (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β : ℝ)) +
    (∑ q ∈ Finset.range (m + 1), 2 / (2 * m + 1) * ((2 * m + 1).choose (2 * q + 1) : ℝ) *
        (T (j + 1 + 2 * (m - q)) β (i + 2 + 2 * q) α : ℝ)) := by
  have : d i α j β m = 2 / (2 * m + 1) * ∑ q ∈ Finset.range (m + 1), ((2 * m + 1).choose (2 * q + 1) : ℚ) *
    (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β + T (j + 1 + 2 * (m - q)) β (i + 2 + 2 * q) α) := by
    unfold d; rfl
  rw [this, ← Finset.sum_add_distrib]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- the double radial integral -/
lemma double (i j m : ℕ) (hm : m ≤ 2) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        ((r ^ (i + 1) * exp (-(α : ℝ) * r)) * (s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s) =
      ENNReal.ofReal (d i α j β m) := by
  set F : ℝ → ℝ → ENNReal := fun r s => ENNReal.ofReal
        ((r ^ (i + 1) * exp (-(α : ℝ) * r)) * (s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s) with hF
  have mF : Measurable (Function.uncurry F) := by
    have := K_meas m
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.mul (by fun_prop) this
  have nn : ∀ (i j : ℕ) {α β : ℚ}, 0 < α → 0 < β → 0 ≤ ∑ q ∈ Finset.range (m + 1), 2 / (2 * m + 1) *
      ((2 * m + 1).choose (2 * q + 1) : ℝ) * (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β : ℝ) := by
    intro i j α β hα hβ
    refine Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (by exact_mod_cast T_nonneg _ _ hα hβ)
  have split : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F r s =
      (∫⁻ s in Ioo 0 r, F r s) + ∫⁻ s in Ioi r, F r s := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    rw [← Ioo_union_Ici_eq_Ioi hr', lintegral_union measurableSet_Ici
      (Set.disjoint_left.2 fun s h1 h2 => not_lt.2 h2 h1.2)]
    congr 1
    exact (setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume) (a := r))).symm
  have hmeas : AEMeasurable (fun r : ℝ => ∫⁻ s in Ioo 0 r, F r s) (volume.restrict (Ioi 0)) := by
    have : (fun r : ℝ => ∫⁻ s in Ioo 0 r, F r s) = fun r => ∫⁻ s, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (Function.uncurry F) (r, s) := by
      funext r
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      simp only [indicator, mem_Ioo, mem_ofPred_eq, Function.uncurry]
      split_ifs <;> rfl
    rw [this]
    have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    exact ((mF.indicator hS).lintegral_prod_right').aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi split, lintegral_add_left' hmeas, swap_tri F mF, d_eq,
    ENNReal.ofReal_add (nn i j hα hβ) (nn j i hβ hα), ← side i j m hα hβ, ← side j i m hβ hα]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    simp only [F]
    rw [K_eq hm (le_of_lt hr)]
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    simp only [F]
    rw [K_symm, K_eq hm (le_of_lt hs)]
    congr 1
    ring

noncomputable def bf (i j m : ℕ) (α β : ℚ) (z : E3 × E3) : ℝ :=
  (‖z.1‖ ^ i * exp (-(α : ℝ) * ‖z.1‖)) * (‖z.2‖ ^ j * exp (-(β : ℝ) * ‖z.2‖)) *
    ((dist z.1 z.2) ^ (2 * m) / dist z.1 z.2)

lemma bf_meas (i j m : ℕ) (α β : ℚ) : Measurable (bf i j m α β) := by
  unfold bf; fun_prop

lemma bf_nonneg (i j m : ℕ) (α β : ℚ) (z : E3 × E3) : 0 ≤ bf i j m α β z := by
  unfold bf; positivity

lemma base_lint (i j m : ℕ) (hm : m ≤ 2) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (bf i j m α β (x, y)) =
      ENNReal.ofReal (8 * π ^ 2 * d i α j β m) := by
  set a : ℝ → ENNReal := fun s => ENNReal.ofReal (s ^ j * exp (-(β : ℝ) * s)) with ha
  set h : ℝ → ENNReal := fun w => ENNReal.ofReal (w ^ (2 * m) / w) with hh
  set M : ℝ → ENNReal := fun r => ∫⁻ s in Ioi (0 : ℝ),
    ENNReal.ofReal ((s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s) with hM
  have mM : Measurable M := by
    have := K_meas m
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
      ENNReal.ofReal ((p.2 ^ (j + 1) * exp (-(β : ℝ) * p.2)) * K m p.1 p.2)) ?_
    exact ENNReal.measurable_ofReal.comp (Measurable.mul (by fun_prop) this)
  have inner : ∀ x : E3, x ≠ 0 → ∫⁻ y : E3, a ‖y‖ * h (dist x y) =
      (ENNReal.ofReal ‖x‖)⁻¹ * (ENNReal.ofReal (2 * π) * M ‖x‖) := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have b := bipolar x hx a h (by fun_prop) (by fun_prop)
    have e : ∫⁻ s in Ioi (0 : ℝ), a s * (ENNReal.ofReal s *
        ∫⁻ w in Ioo |‖x‖ - s| (‖x‖ + s), ENNReal.ofReal w * h w) = M ‖x‖ := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro s hs
      have hs' : (0 : ℝ) < s := hs
      have hab : |‖x‖ - s| ≤ ‖x‖ + s := abs_le.2 ⟨by linarith, by linarith⟩
      have e1 : ∫⁻ w in Ioo |‖x‖ - s| (‖x‖ + s), ENNReal.ofReal w * h w = ENNReal.ofReal (K m ‖x‖ s) := by
        have e2 := lint_pow (abs_nonneg _) hab (2 * m)
        rw [K]
        push_cast at e2
        rw [← e2]
        refine setLIntegral_congr_fun measurableSet_Ioo ?_
        intro w hw
        have hw' : 0 < w := lt_of_le_of_lt (abs_nonneg _) hw.1
        simp only [hh]
        rw [← ENNReal.ofReal_mul hw'.le, mul_div_cancel₀ _ hw'.ne']
      simp only [ha]
      rw [e1, ← ENNReal.ofReal_mul hs'.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [← e, ← b, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hr) ENNReal.ofReal_ne_top, one_mul]
  set G : ℝ → ENNReal := fun r => ENNReal.ofReal (r ^ i * exp (-(α : ℝ) * r)) *
    ((ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal (2 * π) * M r)) with hG
  have mG : Measurable G := by fun_prop
  have e1 : ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (bf i j m α β (x, y)) = ∫⁻ x : E3, G ‖x‖ := by
    refine lintegral_congr_ae ?_
    have : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x hx
    simp only [hG]
    rw [← inner x hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    simp only [ha, hh, bf]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hd : (0 : ℝ) ≤ 4 * π * (2 * π) := by positivity
  rw [e1, lint_radial G mG, show 8 * π ^ 2 * (d i α j β m : ℝ) = 4 * π * (2 * π) * d i α j β m by ring,
    ENNReal.ofReal_mul hd, ENNReal.ofReal_mul (p := 4 * π) (by positivity), mul_assoc, ← double i j m hm hα hβ,
    ← lintegral_const_mul' (ENNReal.ofReal (2 * π)) _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  have hr' : (0 : ℝ) < r := hr
  simp only [hG, hM]
  have e3 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        ((r ^ (i + 1) * exp (-(α : ℝ) * r)) * (s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s) =
      ENNReal.ofReal (r ^ (i + 1) * exp (-(α : ℝ) * r)) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [e3]
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr'
  have e4 : ENNReal.ofReal (r ^ 2) = ENNReal.ofReal r * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul hr'.le, sq]
  have e5 : ENNReal.ofReal (r ^ (i + 1) * exp (-(α : ℝ) * r)) =
      ENNReal.ofReal r * ENNReal.ofReal (r ^ i * exp (-(α : ℝ) * r)) := by
    rw [← ENNReal.ofReal_mul hr'.le]; congr 1; ring
  rw [e4, e5]
  generalize (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((s ^ (j + 1) * exp (-(β : ℝ) * s)) * K m r s)) = Y
  generalize ENNReal.ofReal (r ^ i * exp (-(α : ℝ) * r)) = X
  generalize ENNReal.ofReal (2 * π) = W
  have hc := ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top
  calc ENNReal.ofReal r * ENNReal.ofReal r * (X * ((ENNReal.ofReal r)⁻¹ * (W * Y)))
      = (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) * (W * (ENNReal.ofReal r * X * Y)) := by ring
    _ = W * (ENNReal.ofReal r * X * Y) := by rw [hc, one_mul]

lemma d_nonneg (i j m : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) : 0 ≤ d i α j β m := by
  unfold d
  refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
  have h1 := T_nonneg (i + 1 + 2 * (m - q)) (j + 2 + 2 * q) hα hβ
  have h2 := T_nonneg (j + 1 + 2 * (m - q)) (i + 2 + 2 * q) hβ hα
  positivity

/-- `Pair F v`: the two-electron integrand `F` is integrable with integral `v` -/
def Pair (F : E3 × E3 → ℝ) (v : ℝ) : Prop :=
  Integrable F ((volume : Measure E3).prod volume) ∧ ∫ z, F z ∂((volume : Measure E3).prod volume) = v

theorem pair_base (i j m : ℕ) (hm : m ≤ 2) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    Pair (bf i j m α β) (8 * π ^ 2 * d i α j β m) := by
  have hd : (0 : ℝ) ≤ d i α j β m := by exact_mod_cast d_nonneg i j m hα hβ
  have hl : ∫⁻ z, ENNReal.ofReal (bf i j m α β z) ∂((volume : Measure E3).prod volume) =
      ENNReal.ofReal (8 * π ^ 2 * d i α j β m) := by
    rw [lintegral_prod _ (bf_meas i j m α β).ennreal_ofReal.aemeasurable, base_lint i j m hm hα hβ]
  have nn := bf_nonneg i j m α β
  refine ⟨⟨(bf_meas i j m α β).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall nn), hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall nn)
      (bf_meas i j m α β).aestronglyMeasurable, hl, ENNReal.toReal_ofReal (by positivity)]
end HF
#print axioms HF.pair_base
