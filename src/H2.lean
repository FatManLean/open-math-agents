import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1
import Mathlib

/-!
# Upper bound for the fluoride ion (step H2 of `hartree-fock-binds-a-negative-atomic-ion.R1`)

Credit: @FatManLean

The step asks for ten orthonormal spin-orbitals whose Hartree-Fock energy at `Z = 9` is at most `-99.4593`.
The proof writes them down and computes their energy exactly.

* The orbitals are doubly occupied. The two s orbitals are combinations of the exponentials `e^{-ζ r}` with
  `ζ = 1.4, 2.1, 5.7, 8.5, 14.4`. The three p orbitals are `x_m` times one combination of `e^{-η r}` with
  `η = 1, 2, 3.9, 8.1`. All coefficients are rational. One coefficient is chosen so that the s orbitals are
  exactly orthogonal.
* `bipolar` integrates a function of `‖y‖` and `dist x y` over space; it is used for the electron repulsion.
  Because `x · y = (‖x‖² + ‖y‖² - dist x y²) / 2`, the whole two-electron integrand depends only on
  `‖x‖`, `‖y‖` and `dist x y`.
* `T_spec` and `pair_base` give the elementary two-electron integrals as rational numbers times `8 π²`.
* `weak_of_lipschitz` and `weak_mul_coord` give the weak gradients.
* `closed_shell` reduces the energy of ten spin-orbitals to five real spatial orbitals.
* `energy` states that the energy equals the rational number `Etot`. It is about `-99.459347`, and the final
  comparison is a kernel computation with rational numbers.
-/

open MeasureTheory Set Real
open scoped Nat
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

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

/-- `∫_0^∞ r^n e^{-z r} dr = n!/z^{n+1}` with integrability -/
lemma int_pow_exp (n : ℕ) {z : ℝ} (hz : 0 < z) :
    ∫ r in Ioi (0 : ℝ), r ^ n * exp (-z * r) = n ! / z ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := z) (by positivity) hz
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : ∫ r in Ioi (0 : ℝ), r ^ n * exp (-z * r) =
      ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * exp (-(z * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    simp only [add_sub_cancel_right, rpow_natCast, neg_mul]
  rw [e, h, one_div, inv_rpow hz.le, ← Nat.cast_succ, rpow_natCast]
  field_simp

lemma integrable_pow_exp (n : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-z * r)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [int_pow_exp n hz]
  positivity

/-- upper incomplete integral, as a finite sum -/
noncomputable def U (n : ℕ) (z s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n ! / i ! : ℝ) / z ^ (n - i + 1) * (s ^ i * exp (-z * s))

lemma U_succ (n : ℕ) {z : ℝ} (hz : 0 < z) (s : ℝ) :
    U (n + 1) z s = (n + 1) / z * U n z s + 1 / z * (s ^ (n + 1) * exp (-z * s)) := by
  unfold U
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [show n + 1 - i + 1 = (n - i + 1) + 1 by omega, pow_succ z (n - i + 1), Nat.factorial_succ]
    push_cast
    field_simp
  · simp only [Nat.sub_self, zero_add, pow_one]
    rw [div_self (by positivity)]

lemma int_Ioi_pow_exp (n : ℕ) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in Ioi s, r ^ n * exp (-z * r) = U n z s := by
  have hint : ∀ m : ℕ, IntegrableOn (fun r : ℝ => r ^ m * exp (-z * r)) (Ioi s) := fun m =>
    (integrable_pow_exp m hz).mono_set (Ioi_subset_Ioi hs)
  have tend : ∀ m : ℕ, Filter.Tendsto (fun r : ℝ => r ^ m * exp (-z * r)) Filter.atTop (nhds 0) := by
    intro m
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h2 := (this.comp (Filter.tendsto_id.const_mul_atTop hz)).const_mul (1 / z ^ m)
    simp only [mul_zero] at h2
    refine h2.congr fun r => ?_
    simp only [Function.comp, id]
    rw [mul_pow, neg_mul]
    field_simp
  induction n with
  | zero =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (f := fun r => -(1 / z) * exp (-z * r))
      (f' := fun r => exp (-z * r)) (m := 0) (fun r _ => by
        have := (((hasDerivAt_id r).const_mul (-z)).exp).const_mul (-(1 / z))
        refine HasDerivAt.congr_deriv this ?_
        show -(1 / z) * (Real.exp (-z * r) * (-z * 1)) = Real.exp (-z * r)
        field_simp) (by simpa using hint 0) (by simpa using (tend 0).const_mul (-(1 / z)))
    simp only [U, pow_zero, one_mul]
    rw [h]
    simp
  | succ n ih =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s)
      (f := fun r => -(1 / z) * (r ^ (n + 1) * exp (-z * r)))
      (f' := fun r => r ^ (n + 1) * exp (-z * r) - (n + 1) / z * (r ^ n * exp (-z * r))) (m := 0)
      (fun r _ => by
        have h1 := ((hasDerivAt_id r).const_mul (-z)).exp
        have h2 := (hasDerivAt_pow (n + 1) r).mul h1
        have := h2.const_mul (-(1 / z))
        refine HasDerivAt.congr_deriv this ?_
        show -(1 / z) * ((((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1)) * Real.exp (-z * r) +
          r ^ (n + 1) * (Real.exp (-z * r) * (-z * 1))) = _
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp
        ring) ((hint (n + 1)).sub ((hint n).const_mul _))
      (by simpa using (tend (n + 1)).const_mul (-(1 / z)))
    rw [integral_sub (hint (n + 1)) ((hint n).const_mul _), integral_const_mul, ih] at h
    rw [U_succ n hz s]
    linarith

/-- `T A α B β = ∫_0^∞ s^B e^{-β s} ∫_s^∞ r^A e^{-α r} dr ds` -/
def T (A : ℕ) (α : ℚ) (B : ℕ) (β : ℚ) : ℚ :=
  ((List.range (A + 1)).map fun i =>
    ((A ! / i ! : ℕ) : ℚ) * ((B + i)! : ℕ) / (α ^ (A - i + 1) * (α + β) ^ (B + i + 1))).sum

lemma T_spec (A B : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ => s ^ B * exp (-(β : ℝ) * s) * U A α s) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), s ^ B * exp (-(β : ℝ) * s) * U A α s = (T A α B β : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have e : (fun s : ℝ => s ^ B * exp (-(β : ℝ) * s) * U A α s) =
      fun s : ℝ => ∑ i ∈ Finset.range (A + 1), (A ! / i ! : ℝ) / (α : ℝ) ^ (A - i + 1) *
        (s ^ (B + i) * exp (-((α : ℝ) + β) * s)) := by
    funext s
    rw [U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -((α : ℝ) + β) * s = -(β : ℝ) * s + -(α : ℝ) * s by ring, exp_add, pow_add]
    ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => (integrable_pow_exp (B + i) (by positivity)).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i _ => (integrable_pow_exp (B + i) (by positivity)).const_mul _]
  have hT : T A α B β = ∑ i ∈ Finset.range (A + 1),
      ((A ! / i ! : ℕ) : ℚ) * ((B + i)! : ℕ) / (α ^ (A - i + 1) * (α + β) ^ (B + i + 1)) := by
    unfold T
    rfl
  rw [hT]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ A := by simpa [Nat.lt_succ_iff] using hi
  rw [integral_const_mul, int_pow_exp (B + i) (by positivity : (0 : ℝ) < (α : ℝ) + β),
    Nat.cast_div (Nat.factorial_dvd_factorial hi') (by positivity)]
  field_simp

lemma T_nonneg (A B : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) : 0 ≤ T A α B β := by
  unfold T
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  positivity

lemma U_nonneg (n : ℕ) {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) : 0 ≤ U n z s :=
  Finset.sum_nonneg fun i _ => by positivity

/-- lower Lebesgue integral form of the elementary double integral -/
lemma T_lint (A B : ℕ) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ A * exp (-(α : ℝ) * r)) *
      ENNReal.ofReal (s ^ B * exp (-(β : ℝ) * s)) = ENNReal.ofReal (T A α B β) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  obtain ⟨h1, h2⟩ := T_spec A B hα hβ
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 ?_]
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    simp only
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_pow_exp A hα').mono_set (Ioi_subset_Ioi hs'.le)) ?_, int_Ioi_pow_exp A hα' hs'.le,
      ← ENNReal.ofReal_mul (U_nonneg A hα' hs'.le), mul_comm]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have : (0 : ℝ) < r := lt_trans hs' hr
    simp only [Pi.zero_apply]
    positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    have := U_nonneg A hα' hs'.le
    simp only [Pi.zero_apply]
    positivity

/-- weak gradient of a real Lipschitz function from its line derivatives -/
lemma weak_of_lipschitz {f : E3 → ℝ} {C : NNReal} (hf : LipschitzWith C f) (g : Fin 3 → E3 → ℝ)
    (hg : ∀ α, ∀ᵐ x : E3, HasLineDerivAt ℝ f (g α x) x (EuclideanSpace.single α 1)) :
    IsWeakGradient (fun x => (f x : ℂ)) (fun α x => (g α x : ℂ)) := by
  intro ψ hψ hc α
  set v : E3 := EuclideanSpace.single α 1
  -- real test functions
  have real : ∀ η : E3 → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∫ x, f x * fderiv ℝ η x v = -∫ x, g α x * η x := by
    intro η hη hcη
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcη hη one_ne_zero
    have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hf hD hcη v
    have e1 : ∫ x, lineDeriv ℝ f x v * η x = ∫ x, g α x * η x := by
      refine integral_congr_ae ?_
      filter_upwards [hg α] with x hx
      rw [hx.lineDeriv]
    have e2 : ∫ x, lineDeriv ℝ η x (-v) * f x = -∫ x, f x * fderiv ℝ η x v := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have := ((hη.differentiable one_ne_zero) x).lineDeriv_eq_fderiv (v := -v)
      simp only
      rw [this, map_neg]
      ring
    rw [e1, e2] at h
    linarith
  have hre : ContDiff ℝ 1 (fun x => (ψ x).re) := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ 1 (fun x => (ψ x).im) := Complex.imCLM.contDiff.comp hψ
  have hcre : HasCompactSupport (fun x => (ψ x).re) := hc.comp_left (g := Complex.re) rfl
  have hcim : HasCompactSupport (fun x => (ψ x).im) := hc.comp_left (g := Complex.im) rfl
  have dre : ∀ x, fderiv ℝ (fun x => (ψ x).re) x v = (fderiv ℝ ψ x v).re := by
    intro x
    have := (Complex.reCLM.hasFDerivAt.comp x ((hψ.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x => (ψ x).re) x = Complex.reCLM.comp (fderiv ℝ ψ x) := this
    rw [h2]; rfl
  have dim : ∀ x, fderiv ℝ (fun x => (ψ x).im) x v = (fderiv ℝ ψ x v).im := by
    intro x
    have := (Complex.imCLM.hasFDerivAt.comp x ((hψ.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x => (ψ x).im) x = Complex.imCLM.comp (fderiv ℝ ψ x) := this
    rw [h2]; rfl
  have Rre := real _ hre hcre
  have Rim := real _ him hcim
  simp only [dre] at Rre
  simp only [dim] at Rim
  -- integrability of the two complex integrands
  have cont' : Continuous fun x => fderiv ℝ ψ x v := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sup' : HasCompactSupport fun x => fderiv ℝ ψ x v := by
    refine (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L v) rfl
  have I1 : Integrable fun x => (f x : ℂ) * fderiv ℝ ψ x v :=
    ((Complex.continuous_ofReal.comp hf.continuous).mul cont').integrable_of_hasCompactSupport sup'.mul_left
  have gint : ∀ η : E3 → ℝ, Continuous η → HasCompactSupport η → Integrable fun x => g α x * η x := by
    intro η hη hcη
    have h1 : Integrable fun x => lineDeriv ℝ f x v * η x := by
      have hb : ∀ x, ‖lineDeriv ℝ f x v‖ ≤ C * ‖v‖ := fun x => norm_lineDeriv_le_of_lipschitz ℝ hf
      refine (hη.integrable_of_hasCompactSupport hcη).bdd_mul (c := C * ‖v‖) ?_ (Filter.Eventually.of_forall hb)
      exact (measurable_lineDeriv hf.continuous).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [hg α] with x hx
    rw [hx.lineDeriv]
  have I2 : Integrable fun x => (g α x : ℂ) * ψ x := by
    have a := (gint _ hre.continuous hcre).ofReal (𝕜 := ℂ)
    have b := ((gint _ him.continuous hcim).ofReal (𝕜 := ℂ)).mul_const Complex.I
    refine (a.add b).congr (Filter.Eventually.of_forall fun x => ?_)
    show ((g α x * (ψ x).re : ℝ) : ℂ) + ((g α x * (ψ x).im : ℝ) : ℂ) * Complex.I = (g α x : ℂ) * ψ x
    push_cast
    linear_combination (g α x : ℂ) * Complex.re_add_im (ψ x)
  apply Complex.ext
  · have h1 : (∫ x, (f x : ℂ) * fderiv ℝ ψ x v).re = ∫ x, f x * (fderiv ℝ ψ x v).re := by
      have := (Complex.reCLM.integral_comp_comm I1)
      simp only [Complex.reCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    have h2 : (∫ x, (g α x : ℂ) * ψ x).re = ∫ x, g α x * (ψ x).re := by
      have := (Complex.reCLM.integral_comp_comm I2)
      simp only [Complex.reCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    rw [Complex.neg_re, h1, h2, Rre]
  · have h1 : (∫ x, (f x : ℂ) * fderiv ℝ ψ x v).im = ∫ x, f x * (fderiv ℝ ψ x v).im := by
      have := (Complex.imCLM.integral_comp_comm I1)
      simp only [Complex.imCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    have h2 : (∫ x, (g α x : ℂ) * ψ x).im = ∫ x, g α x * (ψ x).im := by
      have := (Complex.imCLM.integral_comp_comm I2)
      simp only [Complex.imCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    rw [Complex.neg_im, h1, h2, Rim]

/-- multiplication of a weakly differentiable function by a coordinate -/
lemma weak_mul_coord {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsWeakGradient f g)
    (hf : LocallyIntegrable f) (hg : ∀ α, LocallyIntegrable (g α)) (m : Fin 3) :
    IsWeakGradient (fun x => (x m : ℂ) * f x)
      (fun α x => (if α = m then f x else 0) + (x m : ℂ) * g α x) := by
  intro ψ hψ hc α
  set v : E3 := EuclideanSpace.single α 1
  have hcoord : ContDiff ℝ 1 (fun x : E3 => ((x m : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff)
  have hψ' : ContDiff ℝ 1 (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) := hcoord.mul hψ
  have hc' : HasCompactSupport (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) := hc.mul_left
  have key : ∫ x, f x * fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x v =
      -∫ x, g α x * (((x m : ℝ) : ℂ) * ψ x) := h _ hψ' hc' α
  have dv : ∀ x, fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x v =
      (x m : ℂ) * fderiv ℝ ψ x v + (if α = m then ψ x else 0) := by
    intro x
    have h1 : HasFDerivAt (fun x : E3 => ((x m : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) m)) x :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) m : E3 →L[ℝ] ℝ)).hasFDerivAt
    have h2 := h1.mul ((hψ.differentiable one_ne_zero) x).hasFDerivAt
    have h3 : fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x = _ := h2.fderiv
    rw [h3]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    congr 1
    by_cases ham : α = m
    · subst ham; simp [v]
    · simp [v, ham, Ne.symm ham]
  simp only [dv] at key
  have contψ' : Continuous fun x => fderiv ℝ ψ x v := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sup' : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L v) rfl
  have J1 : Integrable fun x => f x * ((x m : ℂ) * fderiv ℝ ψ x v) := by
    have := hf.integrable_smul_right_of_hasCompactSupport (g := fun x => (x m : ℂ) * fderiv ℝ ψ x v)
      (hcoord.continuous.mul contψ') sup'.mul_left
    simpa [smul_eq_mul] using this
  have J2 : Integrable fun x => f x * (if α = m then ψ x else 0) := by
    by_cases ham : α = m
    · simp only [ham, if_true]
      have := hf.integrable_smul_right_of_hasCompactSupport (g := ψ) hψ.continuous hc
      simpa [smul_eq_mul] using this
    · simp [ham]
  have J3 : Integrable fun x => g α x * ((x m : ℂ) * ψ x) := by
    have := (hg α).integrable_smul_right_of_hasCompactSupport (g := fun x => (x m : ℂ) * ψ x)
      (hcoord.continuous.mul hψ.continuous) hc'
    simpa [smul_eq_mul] using this
  have e1 : ∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v + (if α = m then ψ x else 0)) =
      (∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v)) + ∫ x, f x * (if α = m then ψ x else 0) := by
    rw [← integral_add J1 J2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x, ((if α = m then f x else 0) + (x m : ℂ) * g α x) * ψ x =
      (∫ x, f x * (if α = m then ψ x else 0)) + ∫ x, g α x * ((x m : ℂ) * ψ x) := by
    rw [← integral_add J2 J3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases ham : α = m <;> simp [ham] <;> ring
  have e3 : ∫ x, (x m : ℂ) * f x * fderiv ℝ ψ x v = ∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [e3, e2]
  rw [e1] at key
  linear_combination key

/-- spin-orbital labels: spatial orbital and spin -/
def lab : Fin 10 ≃ Fin 5 × Fin 2 := (finProdFinEquiv (m := 5) (n := 2)).symm

/-- doubly occupied spin-orbitals built from five real spatial orbitals -/
noncomputable def spin {X : Type*} (u : Fin 5 → X → ℝ) (i : Fin 10) (x : X) (σ : Fin 2) : ℂ :=
  if (lab i).2 = σ then
    ((u (lab i).1 x : ℝ) : ℂ) else 0

lemma sum10 {M : Type*} [AddCommMonoid M] (F : Fin 5 × Fin 2 → M) :
    ∑ i : Fin 10, F (lab i) = ∑ k : Fin 5, ∑ s : Fin 2, F (k, s) := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp lab F

lemma isH1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero', fun _ => MemLp.zero', ?_⟩
  intro ψ _ _ α
  simp

theorem closed_shell (u : Fin 5 → E3 → ℝ) (G : Fin 5 → Fin 3 → E3 → ℝ)
    (h1 : ∀ k, IsH1 (fun x => (u k x : ℂ)) (fun α x => (G k α x : ℂ)))
    (orth : ∀ k l, ∫ x, u k x * u l x = if k = l then 1 else 0) (Z : ℝ)
    (hint : ∀ k, Integrable fun x => (∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2) :
    ∃ (φ : Fin 10 → E3 → Fin 2 → ℂ) (g : Fin 10 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      hfEnergy Z φ g = 2 * (∫ x, ∑ k, ((∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2)) +
        ∫ x, ∫ y, (2 * ((∑ k, u k x ^ 2) * ∑ k, u k y ^ 2) - (∑ k, u k x * u k y) ^ 2) / dist x y := by
  refine ⟨spin u, fun i σ α x => spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ, ⟨?_, ?_⟩, ?_⟩
  · intro i σ
    by_cases h : (lab i).2 = σ
    · simp only [spin, if_pos h]
      exact h1 _
    · simp only [spin, if_neg h]
      exact isH1_zero
  · intro i j
    set p : Fin 5 × Fin 2 := lab i with hp
    set q : Fin 5 × Fin 2 := lab j with hq
    have hij : i = j ↔ p = q := by
      rw [hp, hq]; exact (lab.injective.eq_iff).symm
    have e : ∀ σ, ∫ x, starRingEnd ℂ (spin u i x σ) * spin u j x σ =
        if p.2 = σ ∧ q.2 = σ then (((if p.1 = q.1 then 1 else 0 : ℝ)) : ℂ) else 0 := by
      intro σ
      by_cases h1 : p.2 = σ
      · by_cases h2 : q.2 = σ
        · rw [if_pos ⟨h1, h2⟩, ← orth p.1 q.1, ← integral_complex_ofReal]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [spin]
          rw [← hp, ← hq, if_pos h1, if_pos h2, Complex.conj_ofReal]
          push_cast; rfl
        · rw [if_neg (fun h => h2 h.2)]
          simp only [spin]
          rw [← hq]
          simp [if_neg h2]
      · rw [if_neg (fun h => h1 h.1)]
        simp only [spin]
        rw [← hp]
        simp [if_neg h1]
    simp only [e]
    by_cases h : i = j
    · have hpq := hij.1 h
      rw [if_pos h, ← hpq]
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.1.symm)]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h3 : p.2 = σ ∧ q.2 = σ
      · rw [if_pos h3, if_neg]
        · simp
        · intro h4
          exact h (hij.2 (Prod.ext h4 (h3.1.trans h3.2.symm)))
      · rw [if_neg h3]
  · -- the energy
    have one : ∑ i : Fin 10, ∑ σ : Fin 2, (∫ x, ((∑ α, ‖spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ‖ ^ 2) / 2 -
        Z / ‖x‖ * ‖spin u i x σ‖ ^ 2)) = 2 * (∫ x, ∑ k, ((∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2)) := by
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℝ, F = fun p : Fin 5 × Fin 2 => ∫ x, ((∑ α, G p.1 α x ^ 2) / 2 - Z / ‖x‖ * u p.1 x ^ 2) := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, ∑ σ : Fin 2, (∫ x, ((∑ α, ‖spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ‖ ^ 2) / 2 -
          Z / ‖x‖ * ‖spin u i x σ‖ ^ 2)) = F
            (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        rw [Finset.sum_eq_single p.2]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [spin, ← hp, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro b _ hb
          simp only [spin, ← hp, if_neg hb.symm]
          simp
        · simp
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF, integral_finsetSum _ fun k _ => hint k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]; ring
    have den : ∀ x, density (spin u) x = 2 * ∑ k, u k x ^ 2 := by
      intro x
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℝ, F = fun p : Fin 5 × Fin 2 => u p.1 x ^ 2 := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, ∑ σ : Fin 2, ‖spin u i x σ‖ ^ 2 =
          F (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        rw [Finset.sum_eq_single p.2]
        · simp only [spin, ← hp, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro b _ hb
          simp only [spin, ← hp, if_neg hb.symm]
          simp
        · simp
      unfold density
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]; ring
    have dm : ∀ x σ y τ, densityMatrix (spin u) x σ y τ =
        if σ = τ then ((∑ k, u k x * u k y : ℝ) : ℂ) else 0 := by
      intro x σ y τ
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℂ, F = fun p : Fin 5 × Fin 2 => if p.2 = σ ∧ p.2 = τ then ((u p.1 x * u p.1 y : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, spin u i x σ * starRingEnd ℂ (spin u i y τ) =
          F
            (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        simp only [spin, ← hp]
        by_cases h1 : p.2 = σ
        · by_cases h2 : p.2 = τ
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Complex.conj_ofReal]; push_cast; rfl
          · rw [if_neg h2, if_neg (show ¬(p.2 = σ ∧ p.2 = τ) from fun h => h2 h.2)]; simp
        · rw [if_neg h1, if_neg (show ¬(p.2 = σ ∧ p.2 = τ) from fun h => h1 h.1)]; simp
      unfold densityMatrix
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF]
      by_cases h : σ = τ
      · subst h
        rw [if_pos rfl, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single σ]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
        exact if_neg fun h1 => h (h1.1.symm.trans h1.2)
    unfold hfEnergy
    rw [one]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [den, dm, Fin.sum_univ_two]
    norm_num
    rw [show ((∑ k, (u k x : ℂ) * (u k y : ℂ))) = ((∑ k, u k x * u k y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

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

abbrev T1 := ℚ × ℕ × ℚ
def mulL (A B : List T1) : List T1 :=
  A.flatMap fun a => B.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def ins (t : T1) : List T1 → List T1
  | [] => [t]
  | u :: L => if t.2 = u.2 then (t.1 + u.1, u.2) :: L else u :: ins t L
def comb (A : List T1) : List T1 := A.foldr ins []
def shL (j : ℕ) (A : List T1) : List T1 := A.map fun a => (a.1, a.2.1 + j, a.2.2)
def scL (c : ℚ) (A : List T1) : List T1 := A.map fun a => (c * a.1, a.2.1, a.2.2)
def derL (A : List T1) : List T1 := A.map fun a => (-(a.1 * a.2.2), a.2.1, a.2.2)
def I1 (A : List T1) : ℚ := (A.map fun a => a.1 * ((a.2.1 ! : ℕ) : ℚ) / a.2.2 ^ (a.2.1 + 1)).sum
def V (A B : List T1) (m : ℕ) : ℚ :=
  (A.map fun a => (B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum).sum
def PosL (A : List T1) : Prop := ∀ a ∈ A, 0 < a.2.2
def Pow0 (A : List T1) : Prop := ∀ a ∈ A, a.2.1 = 0

noncomputable def tm (a : T1) (r : ℝ) : ℝ := (a.1 : ℝ) * (r ^ a.2.1 * exp (-(a.2.2 : ℝ) * r))
noncomputable def ev (A : List T1) (r : ℝ) : ℝ := (A.map fun a => tm a r).sum

lemma ev_nil (r : ℝ) : ev [] r = 0 := rfl
lemma ev_cons (a : T1) (A : List T1) (r : ℝ) : ev (a :: A) r = tm a r + ev A r := by
  simp [ev]
lemma ev_append (A B : List T1) (r : ℝ) : ev (A ++ B) r = ev A r + ev B r := by
  simp [ev]
lemma ev_mulL (A B : List T1) (r : ℝ) : ev (mulL A B) r = ev A r * ev B r := by
  induction A with
  | nil => simp [mulL, ev]
  | cons a A ih =>
    have h : mulL (a :: A) B = (B.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) ++ mulL A B := by
      simp [mulL]
    rw [h, ev_append, ih, ev_cons, add_mul]
    congr 1
    clear h ih
    induction B with
    | nil => simp [ev]
    | cons b B ih =>
      rw [List.map_cons, ev_cons, ev_cons, ih, mul_add]
      congr 1
      unfold tm
      push_cast
      rw [pow_add, show -((a.2.2 : ℝ) + b.2.2) * r = -(a.2.2 : ℝ) * r + -(b.2.2 : ℝ) * r by ring, exp_add]
      ring
lemma ev_ins (t : T1) (A : List T1) (r : ℝ) : ev (ins t A) r = tm t r + ev A r := by
  induction A with
  | nil => simp [ins, ev]
  | cons u A ih =>
    unfold ins
    split_ifs with h
    · rw [ev_cons, ev_cons]
      unfold tm
      rw [h]
      push_cast
      ring
    · rw [ev_cons, ev_cons, ih]
      ring
lemma ev_comb (A : List T1) (r : ℝ) : ev (comb A) r = ev A r := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have : comb (a :: A) = ins a (comb A) := rfl
    rw [this, ev_ins, ih, ev_cons]
lemma ev_shL (j : ℕ) (A : List T1) (r : ℝ) : ev (shL j A) r = r ^ j * ev A r := by
  induction A with
  | nil => simp [shL, ev]
  | cons a A ih =>
    have : shL j (a :: A) = (a.1, a.2.1 + j, a.2.2) :: shL j A := rfl
    rw [this, ev_cons, ev_cons, ih, mul_add]
    congr 1
    unfold tm
    rw [pow_add]
    ring
lemma ev_scL (c : ℚ) (A : List T1) (r : ℝ) : ev (scL c A) r = c * ev A r := by
  induction A with
  | nil => simp [scL, ev]
  | cons a A ih =>
    have : scL c (a :: A) = (c * a.1, a.2.1, a.2.2) :: scL c A := rfl
    rw [this, ev_cons, ev_cons, ih, mul_add]
    congr 1
    unfold tm
    push_cast
    ring
lemma ev_cont (A : List T1) : Continuous (ev A) := by
  induction A with
  | nil => exact continuous_const
  | cons a A ih =>
    have : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    rw [this]
    refine Continuous.add ?_ ih
    unfold tm; fun_prop
lemma ev_deriv (A : List T1) (h : Pow0 A) (r : ℝ) : HasDerivAt (ev A) (ev (derL A) r) r := by
  induction A with
  | nil => exact hasDerivAt_const r 0
  | cons a A ih =>
    have e : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    have e2 : derL (a :: A) = (-(a.1 * a.2.2), a.2.1, a.2.2) :: derL A := rfl
    have ha : a.2.1 = 0 := h a (by simp)
    rw [e, e2, ev_cons]
    refine HasDerivAt.add ?_ (ih fun b hb => h b (by simp [hb]))
    unfold tm
    simp only [ha, pow_zero, one_mul]
    have h1 := (((hasDerivAt_id r).const_mul (-(a.2.2 : ℝ))).exp).const_mul (a.1 : ℝ)
    refine HasDerivAt.congr_deriv h1 ?_
    show (a.1 : ℝ) * (exp (-(a.2.2 : ℝ) * r) * (-(a.2.2 : ℝ) * 1)) = _
    push_cast
    ring

lemma pos_tail {a : T1} {A : List T1} (h : PosL (a :: A)) : PosL A := fun b hb => h b (by simp [hb])
lemma pos_shL (j : ℕ) {A : List T1} (h : PosL A) : PosL (shL j A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_mulL {A B : List T1} (hA : PosL A) (hB : PosL B) : PosL (mulL A B) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact add_pos (hA a ha) (hB c hc)
lemma pos_derL {A : List T1} (h : PosL A) : PosL (derL A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_scL (c : ℚ) {A : List T1} (h : PosL A) : PosL (scL c A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_append {A B : List T1} (hA : PosL A) (hB : PosL B) : PosL (A ++ B) := by
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · exact hA b h
  · exact hB b h
lemma pos_ins {t : T1} {A : List T1} (ht : 0 < t.2.2) (h : PosL A) : PosL (ins t A) := by
  induction A with
  | nil => intro b hb; simp only [ins, List.mem_singleton] at hb; rw [hb]; exact ht
  | cons u A ih =>
    unfold ins
    split_ifs with he
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h u (by simp)
      · exact h b (by simp [hb])
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h b (by simp)
      · exact ih (pos_tail h) b hb
lemma pos_comb {A : List T1} (h : PosL A) : PosL (comb A) := by
  induction A with
  | nil => intro b hb; simp [comb] at hb
  | cons a A ih => exact pos_ins (h a (by simp)) (ih (pos_tail h))

/-- one-dimensional radial integral -/
lemma int1 (A : List T1) (h : PosL A) :
    IntegrableOn (ev A) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), ev A r = I1 A := by
  induction A with
  | nil => exact ⟨integrable_zero _ _ _, by simp [ev, I1]⟩
  | cons a A ih =>
    obtain ⟨i1, i2⟩ := ih (pos_tail h)
    have ha : (0 : ℝ) < a.2.2 := by exact_mod_cast h a (by simp)
    have e : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    have j1 : IntegrableOn (tm a) (Ioi 0) := (integrable_pow_exp a.2.1 ha).const_mul _
    have j2 : ∫ r in Ioi (0 : ℝ), tm a r = (a.1 : ℝ) * (a.2.1 ! / (a.2.2 : ℝ) ^ (a.2.1 + 1)) := by
      unfold tm
      rw [integral_const_mul, int_pow_exp a.2.1 ha]
    refine ⟨by rw [e]; exact j1.add i1, ?_⟩
    have e3 : I1 (a :: A) = a.1 * ((a.2.1 ! : ℕ) : ℚ) / a.2.2 ^ (a.2.1 + 1) + I1 A := by simp [I1]
    rw [e, integral_add j1 i1, j2, i2, e3]
    push_cast
    ring

lemma vol_ball : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

lemma dim3 : Module.finrank ℝ E3 = 3 := by simp

/-- radial integrals in space from a one-dimensional list -/
lemma rad_gen (f : ℝ → ℝ) (A : List T1) (h : PosL A) (hf : ∀ r : ℝ, 0 < r → r ^ 2 * f r = ev A r) :
    Integrable (fun x : E3 => f ‖x‖) ∧ ∫ x : E3, f ‖x‖ = 4 * π * I1 A := by
  obtain ⟨i1, i2⟩ := int1 A h
  have e : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y) (ev A) (Ioi 0) := by
    intro y hy
    simp only [dim3, smul_eq_mul]
    exact hf y hy
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure E3)]
    exact (integrableOn_congr_fun e measurableSet_Ioi).2 i1
  · rw [integral_fun_norm_addHaar (volume : Measure E3) f, setIntegral_congr_fun measurableSet_Ioi e, i2, vol_ball,
      dim3]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

lemma rad (A : List T1) (h : PosL A) :
    Integrable (fun x : E3 => ev A ‖x‖) ∧ ∫ x : E3, ev A ‖x‖ = 4 * π * I1 (shL 2 A) :=
  rad_gen (ev A) (shL 2 A) (pos_shL 2 h) fun r _ => (ev_shL 2 A r).symm

lemma rad_inv (A : List T1) (h : PosL A) :
    Integrable (fun x : E3 => ev A ‖x‖ / ‖x‖) ∧ ∫ x : E3, ev A ‖x‖ / ‖x‖ = 4 * π * I1 (shL 1 A) :=
  rad_gen (fun r => ev A r / r) (shL 1 A) (pos_shL 1 h) fun r hr => by
    rw [ev_shL]; field_simp

lemma ev_memLp (A : List T1) (h : PosL A) : MemLp (fun x : E3 => ev A ‖x‖) 2 := by
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (rad (mulL A A) (pos_mulL h h)).1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ev_mulL, sq]

namespace Pair
lemma add {F G : E3 × E3 → ℝ} {v w : ℝ} (h : Pair F v) (k : Pair G w) : Pair (fun z => F z + G z) (v + w) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩
lemma smul {F : E3 × E3 → ℝ} {v : ℝ} (c : ℝ) (h : Pair F v) : Pair (fun z => c * F z) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
lemma congr {F G : E3 × E3 → ℝ} {v w : ℝ} (h : Pair F v) (e : ∀ z, G z = F z) (e' : w = v) : Pair G w := by
  have : G = F := funext e
  rw [this, e']; exact h
lemma zero : Pair (fun _ => 0) 0 := ⟨integrable_zero _ _ _, by simp⟩
lemma swap {F : E3 × E3 → ℝ} {v : ℝ} (h : Pair F v) : Pair (fun z => F (z.2, z.1)) v := by
  have mp : MeasurePreserving (Prod.swap : E3 × E3 → E3 × E3) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  refine ⟨h.1.swap, ?_⟩
  have := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) F
  rw [← h.2, ← this]
  rfl
end Pair

/-- two-electron integrals of products of lists -/
theorem pair_V (A B : List T1) (hA : PosL A) (hB : PosL B) (m : ℕ) (hm : m ≤ 2) :
    Pair (fun z => ev A ‖z.1‖ * ev B ‖z.2‖ * ((dist z.1 z.2) ^ (2 * m) / dist z.1 z.2))
      (8 * π ^ 2 * V A B m) := by
  induction A with
  | nil => exact Pair.zero.congr (fun z => by simp [ev]) (by simp [V])
  | cons a A ih =>
    have h1 : Pair (fun z => tm a ‖z.1‖ * ev B ‖z.2‖ * ((dist z.1 z.2) ^ (2 * m) / dist z.1 z.2))
        (8 * π ^ 2 * ((B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum : ℚ)) := by
      clear ih
      induction B with
      | nil => exact Pair.zero.congr (fun z => by simp [ev]) (by simp)
      | cons b B ih =>
        have h2 := (pair_base a.2.1 b.2.1 m hm (hA a (by simp)) (hB b (by simp))).smul ((a.1 : ℝ) * b.1)
        refine (h2.add (ih (pos_tail hB))).congr (fun z => ?_) ?_
        · rw [ev_cons]; unfold tm bf; ring
        · rw [List.map_cons, List.sum_cons]; push_cast; ring
    refine (h1.add (ih (pos_tail hA))).congr (fun z => ?_) ?_
    · rw [ev_cons]; ring
    · have : V (a :: A) B m = (B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum + V A B m := by
        simp [V]
      rw [this]; push_cast; ring

/-! ### Weak gradients of the orbitals -/

lemma exp_lip {z a b : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-z * a) - exp (-z * b)| ≤ z * |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |exp (-z * a) - exp (-z * b)| ≤ z * |a - b| := by
    intro a b ha hab
    have h1 : exp (-z * b) ≤ exp (-z * a) := exp_le_exp.2 (by nlinarith)
    have h2 : exp (-z * a) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg hz ha])
    have h3 : exp (-z * b) = exp (-z * a) * exp (-z * (b - a)) := by rw [← exp_add]; ring_nf
    have h4 := add_one_le_exp (-z * (b - a))
    have h5 : 0 ≤ z * (b - a) := mul_nonneg hz (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h6 : exp (-z * a) - exp (-z * b) = exp (-z * a) * (1 - exp (-z * (b - a))) := by rw [h3]; ring
    rw [h6]
    have h7 : 1 - exp (-z * (b - a)) ≤ z * (b - a) := by linarith
    have h8 : exp (-z * (b - a)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    calc exp (-z * a) * (1 - exp (-z * (b - a))) ≤ 1 * (z * (b - a)) :=
          mul_le_mul h2 h7 (by linarith) zero_le_one
      _ = z * -(a - b) := by ring
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a hb h

lemma ev_lip (A : List T1) (h : PosL A) (h0 : Pow0 A) :
    ∃ C : NNReal, LipschitzWith C (fun x : E3 => ev A ‖x‖) := by
  induction A with
  | nil => exact ⟨0, by simp [ev, LipschitzWith.const']⟩
  | cons a A ih =>
    obtain ⟨C, hC⟩ := ih (pos_tail h) fun b hb => h0 b (by simp [hb])
    have ha : (0 : ℝ) < a.2.2 := by exact_mod_cast h a (by simp)
    have h1 : LipschitzWith (Real.toNNReal (|(a.1 : ℝ)| * a.2.2)) (fun x : E3 => tm a ‖x‖) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      unfold tm
      simp only [h0 a (by simp), pow_zero, one_mul]
      rw [← mul_sub, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (exp_lip ha.le (norm_nonneg x) (norm_nonneg y)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    have e : (fun x : E3 => ev (a :: A) ‖x‖) = fun x : E3 => tm a ‖x‖ + ev A ‖x‖ :=
      funext fun x => ev_cons a A ‖x‖
    exact ⟨_, by rw [e]; exact h1.add hC⟩

lemma norm_line {x : E3} (hx : x ≠ 0) (α : Fin 3) :
    HasLineDerivAt ℝ (fun x : E3 => ‖x‖) (x α / ‖x‖) x (EuclideanSpace.single α 1) := by
  unfold HasLineDerivAt
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : (fun t : ℝ => ‖x + t • (EuclideanSpace.single α 1 : E3)‖) =
      fun t : ℝ => √(‖x‖ ^ 2 + 2 * x α * t + t ^ 2) := by
    funext t
    rw [← sqrt_sq (norm_nonneg (x + t • (EuclideanSpace.single α 1 : E3))), norm_add_sq_real,
      inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, one_mul, Real.norm_eq_abs, sq_abs,
      starRingEnd_apply, star_trivial]
    congr 1; ring
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * x α * t + t ^ 2) (2 * x α) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * x α)).const_add (‖x‖ ^ 2)).add (hasDerivAt_pow 2 (0 : ℝ))
    refine HasDerivAt.congr_deriv this ?_
    simp
  have h2 := h1.sqrt (by simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity)
  refine HasDerivAt.congr_deriv h2 ?_
  rw [show ‖x‖ ^ 2 + 2 * x α * 0 + 0 ^ 2 = ‖x‖ ^ 2 by ring, sqrt_sq hr.le, mul_div_mul_left _ _ two_ne_zero]

lemma ev_line (A : List T1) (h0 : Pow0 A) {x : E3} (hx : x ≠ 0) (α : Fin 3) :
    HasLineDerivAt ℝ (fun x : E3 => ev A ‖x‖) (ev (derL A) ‖x‖ * (x α / ‖x‖)) x (EuclideanSpace.single α 1) := by
  have h1 := norm_line hx α
  unfold HasLineDerivAt at h1 ⊢
  have h2 : HasDerivAt (ev A) (ev (derL A) ‖x + (0 : ℝ) • (EuclideanSpace.single α 1 : E3)‖)
      ‖x + (0 : ℝ) • (EuclideanSpace.single α 1 : E3)‖ := ev_deriv A h0 _
  have h3 := HasDerivAt.comp (0 : ℝ) h2 h1
  refine HasDerivAt.congr_deriv h3 ?_
  simp

lemma ae_ne : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]

lemma comp_le (x : E3) (α : Fin 3) : |x α| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x α
  simpa using this

lemma quot_le (x : E3) (α : Fin 3) : |x α / ‖x‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (comp_le x α) (norm_nonneg _)

lemma meas_quot (A : List T1) (α : Fin 3) : Measurable fun x : E3 => ev A ‖x‖ * (x α / ‖x‖) := by
  have := (ev_cont A).measurable
  exact (this.comp measurable_norm).mul (by fun_prop)

/-- the spherical function `x ↦ ev A ‖x‖` is in `H¹` -/
lemma s_h1 (A : List T1) (h : PosL A) (h0 : Pow0 A) :
    IsH1 (fun x : E3 => ((ev A ‖x‖ : ℝ) : ℂ)) (fun α x => ((ev (derL A) ‖x‖ * (x α / ‖x‖) : ℝ) : ℂ)) := by
  refine ⟨(ev_memLp A h).ofReal, fun α => ?_, ?_⟩
  · refine MemLp.ofReal (K := ℂ) (f := fun x : E3 => ev (derL A) ‖x‖ * (x α / ‖x‖)) ?_
    refine (ev_memLp (derL A) (pos_derL h)).mono (meas_quot _ α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (quot_le x α)
  · obtain ⟨C, hC⟩ := ev_lip A h h0
    exact weak_of_lipschitz hC _ fun α => by
      filter_upwards [ae_ne] with x hx
      exact ev_line A h0 hx α

lemma weak_congr {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (e : ∀ x, f' x = f x)
    (e' : ∀ α x, g' α x = g α x) : IsH1 f' g' := by
  have h1 : f' = f := funext e
  have h2 : g' = g := funext fun α => funext fun x => e' α x
  rw [h1, h2]; exact h

lemma h1_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (c : ℂ) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  refine ⟨h.1.const_mul c, fun α => (h.2.1 α).const_mul c, ?_⟩
  intro ψ hψ hc α
  have := h.2.2 ψ hψ hc α
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, this, mul_neg]

/-- `x ↦ x_m ev A ‖x‖` is in `H¹` -/
lemma p_h1 (A : List T1) (h : PosL A) (h0 : Pow0 A) (m : Fin 3) :
    IsH1 (fun x : E3 => ((x m * ev A ‖x‖ : ℝ) : ℂ))
      (fun α x => (((if α = m then ev A ‖x‖ else 0) + x m * (ev (derL A) ‖x‖ * (x α / ‖x‖)) : ℝ) : ℂ)) := by
  have hs := s_h1 A h h0
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  have b : ∀ (B : List T1), PosL B → ∀ f : E3 → ℝ, Measurable f → (∀ x, |f x| ≤ |ev B ‖x‖|) →
      MemLp (fun x => ‖x‖ * f x) 2 := by
    intro B hB f hf hle
    refine (ev_memLp (shL 1 B) (pos_shL 1 hB)).mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, pow_one, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hle x) (abs_nonneg _)
  have b2 : ∀ (B : List T1), PosL B → ∀ f : E3 → ℝ, Measurable f → (∀ x, |f x| ≤ |ev B ‖x‖|) →
      MemLp (fun x => x m * f x) 2 := by
    intro B hB f hf hle
    refine (b B hB f hf hle).mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_right (comp_le x m) (abs_nonneg _)
  refine ⟨?_, fun α => ?_, ?_⟩
  · exact MemLp.ofReal (K := ℂ) (b2 A h _ hc.measurable fun x => le_rfl)
  · refine MemLp.ofReal (K := ℂ) (f := fun x : E3 => (if α = m then ev A ‖x‖ else 0) +
      x m * (ev (derL A) ‖x‖ * (x α / ‖x‖))) ?_
    refine MemLp.add (f := fun x : E3 => if α = m then ev A ‖x‖ else 0) ?_
      (b2 (derL A) (pos_derL h) _ (meas_quot _ α) fun x => ?_)
    · by_cases ha : α = m
      · simp only [if_pos ha]; exact ev_memLp A h
      · simp only [if_neg ha]; exact MemLp.zero'
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (quot_le x α)
  · have hw := weak_mul_coord hs.2.2 (hs.1.locallyIntegrable one_le_two)
      (fun α => (hs.2.1 α).locallyIntegrable one_le_two) m
    intro ψ hψ hc α
    have := hw ψ hψ hc α
    convert this using 2
    · funext x; push_cast; rfl
    · congr 1; funext x
      by_cases ha : α = m <;> simp [ha]

/-! ### Symmetry of integrals -/

noncomputable def refl (m : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = m then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma refl_apply (m : Fin 3) (x : E3) (i : Fin 3) : refl m x i = if i = m then -x i else x i := by
  unfold refl
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = m <;> simp [h]

noncomputable def perm (m n : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap m n)

lemma perm_apply (m n : Fin 3) (x : E3) : perm m n x m = x n := by
  unfold perm
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

/-- a function odd under `x_m ↦ -x_m` integrates to zero -/
lemma odd_zero (m : Fin 3) (f : E3 → ℝ) (h : ∀ x, f (refl m x) = -f x) : ∫ x, f x = 0 := by
  have h1 := (refl m).measurePreserving.integral_comp (refl m).toHomeomorph.measurableEmbedding f
  simp only [h, integral_neg] at h1
  linarith

lemma sq_sum (x : E3) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_e3, sq_sqrt (by positivity)]; ring

lemma coord_sq (A : List T1) (h : PosL A) (m : Fin 3) :
    Integrable (fun x : E3 => x m ^ 2 * ev A ‖x‖) ∧
      ∫ x : E3, x m ^ 2 * ev A ‖x‖ = 4 * π * (I1 (shL 4 A) / 3 : ℚ) := by
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  obtain ⟨i1, i2⟩ := rad (shL 2 A) (pos_shL 2 h)
  have hint : ∀ m : Fin 3, Integrable (fun x : E3 => x m ^ 2 * ev A ‖x‖) := by
    intro m
    refine i1.mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_pow, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (abs_nonneg _) (comp_le x m) 2
  have eq : ∀ m n : Fin 3, ∫ x : E3, x m ^ 2 * ev A ‖x‖ = ∫ x : E3, x n ^ 2 * ev A ‖x‖ := by
    intro m n
    have h1 := (perm m n).measurePreserving.integral_comp (perm m n).toHomeomorph.measurableEmbedding
      (fun x : E3 => x m ^ 2 * ev A ‖x‖)
    simp only [LinearIsometryEquiv.norm_map, perm_apply] at h1
    exact h1.symm
  refine ⟨hint m, ?_⟩
  have hsum : (∫ x : E3, x 0 ^ 2 * ev A ‖x‖) + (∫ x : E3, x 1 ^ 2 * ev A ‖x‖) + (∫ x : E3, x 2 ^ 2 * ev A ‖x‖) =
      4 * π * I1 (shL 2 (shL 2 A)) := by
    have h01 : Integrable (fun x : E3 => x 0 ^ 2 * ev A ‖x‖ + x 1 ^ 2 * ev A ‖x‖) := (hint 0).add (hint 1)
    rw [← i2, ← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [ev_shL, ← sq_sum x]; ring
  have h4 : shL 2 (shL 2 A) = shL 4 A := by
    unfold shL; rw [List.map_map]; rfl
  rw [eq 1 0, eq 2 0, h4] at hsum
  rw [eq m 0]
  push_cast
  linarith

/-- normalisation constant -/
noncomputable def cst (N : ℚ) : ℝ := 1 / √(4 * π * N)
lemma cst_sq {N : ℚ} (h : 0 < N) : cst N ^ 2 = 1 / (4 * π) * (N : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  unfold cst
  rw [div_pow, sq_sqrt (by positivity)]
  field_simp

noncomputable def orb (A B P : List T1) (cA cB cP : ℝ) : Fin 5 → E3 → ℝ :=
  ![fun x => cA * ev A ‖x‖, fun x => cB * ev B ‖x‖, fun x => cP * (x 0 * ev P ‖x‖),
    fun x => cP * (x 1 * ev P ‖x‖), fun x => cP * (x 2 * ev P ‖x‖)]
noncomputable def gs (A : List T1) (c : ℝ) (α : Fin 3) (x : E3) : ℝ := c * (ev (derL A) ‖x‖ * (x α / ‖x‖))
noncomputable def gp (P : List T1) (c : ℝ) (m : Fin 3) (α : Fin 3) (x : E3) : ℝ :=
  c * ((if α = m then ev P ‖x‖ else 0) + x m * (ev (derL P) ‖x‖ * (x α / ‖x‖)))
noncomputable def gorb (A B P : List T1) (cA cB cP : ℝ) : Fin 5 → Fin 3 → E3 → ℝ :=
  ![gs A cA, gs B cB, gp P cP 0, gp P cP 1, gp P cP 2]

lemma orb_h1 {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) (cA cB cP : ℝ) (k : Fin 5) :
    IsH1 (fun x => ((orb A B P cA cB cP k x : ℝ) : ℂ)) (fun α x => ((gorb A B P cA cB cP k α x : ℝ) : ℂ)) := by
  have hs : ∀ (A : List T1) (_ : PosL A) (_ : Pow0 A) (c : ℝ),
      IsH1 (fun x : E3 => ((c * ev A ‖x‖ : ℝ) : ℂ)) (fun α x => ((gs A c α x : ℝ) : ℂ)) := fun A h z c =>
    weak_congr (h1_smul (s_h1 A h z) (c : ℂ)) (fun x => Complex.ofReal_mul _ _) (fun α x => Complex.ofReal_mul _ _)
  have hp : ∀ (m : Fin 3) (c : ℝ),
      IsH1 (fun x : E3 => ((c * (x m * ev P ‖x‖) : ℝ) : ℂ)) (fun α x => ((gp P c m α x : ℝ) : ℂ)) := fun m c =>
    weak_congr (h1_smul (p_h1 P hP zP m) (c : ℂ)) (fun x => Complex.ofReal_mul _ _) (fun α x => Complex.ofReal_mul _ _)
  fin_cases k
  · exact hs A hA zA cA
  · exact hs B hB zB cB
  · exact hp 0 cP
  · exact hp 1 cP
  · exact hp 2 cP

/-- `Ra F v`: the one-electron integrand `F` is integrable with integral `v` -/
def Ra (F : E3 → ℝ) (v : ℝ) : Prop := Integrable F ∧ ∫ x, F x = v
lemma Ra.add {F G : E3 → ℝ} {v w : ℝ} (h : Ra F v) (k : Ra G w) : Ra (fun z => F z + G z) (v + w) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩
lemma Ra.smul {F : E3 → ℝ} {v : ℝ} (c : ℝ) (h : Ra F v) : Ra (fun z => c * F z) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

lemma orth {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np)
    (e1 : N1 = I1 (shL 2 (comb (mulL A A)))) (e2 : N2 = I1 (shL 2 (comb (mulL B B))))
    (ep : Np = I1 (shL 4 (comb (mulL P P))) / 3) (e12 : I1 (shL 2 (mulL A B)) = 0) (k l : Fin 5) :
    ∫ x, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) l x =
      if k = l then 1 else 0 := by
  have q1 : (0 : ℝ) < N1 := by exact_mod_cast p1
  have q2 : (0 : ℝ) < N2 := by exact_mod_cast p2
  have qp : (0 : ℝ) < Np := by exact_mod_cast pp
  have ns : ∀ (A : List T1) (_ : PosL A) (N : ℚ) (_ : 0 < N) (_ : N = I1 (shL 2 (comb (mulL A A)))),
      ∫ x : E3, cst N * ev A ‖x‖ * (cst N * ev A ‖x‖) = 1 := by
    intro A hA N p e
    have q : (0 : ℝ) < N := by exact_mod_cast p
    have h := (rad (comb (mulL A A)) (pos_comb (pos_mulL hA hA))).2
    rw [← e] at h
    have e3 : ∀ x : E3, cst N * ev A ‖x‖ * (cst N * ev A ‖x‖) = cst N ^ 2 * ev (comb (mulL A A)) ‖x‖ := by
      intro x; rw [ev_comb, ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h, cst_sq p]
    field_simp
  have nA := ns A hA N1 p1 e1
  have nB := ns B hB N2 p2 e2
  have oAB : ∫ x : E3, cst N1 * ev A ‖x‖ * (cst N2 * ev B ‖x‖) = 0 := by
    have h := (rad (mulL A B) (pos_mulL hA hB)).2
    rw [e12] at h
    have e3 : ∀ x : E3, cst N1 * ev A ‖x‖ * (cst N2 * ev B ‖x‖) = cst N1 * cst N2 * ev (mulL A B) ‖x‖ := by
      intro x; rw [ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h]
    simp
  have oBA : ∫ x : E3, cst N2 * ev B ‖x‖ * (cst N1 * ev A ‖x‖) = 0 := by
    rw [← oAB]; congr 1; funext x; ring
  have sp : ∀ (Q : List T1) (c : ℝ) (m : Fin 3), ∫ x : E3, c * ev Q ‖x‖ * (cst Np * (x m * ev P ‖x‖)) = 0 := by
    intro Q c m
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, if_pos rfl]; ring
  have ps : ∀ (Q : List T1) (c : ℝ) (m : Fin 3), ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (c * ev Q ‖x‖) = 0 := by
    intro Q c m
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, if_pos rfl]; ring
  have pq : ∀ m n : Fin 3, m ≠ n →
      ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x n * ev P ‖x‖)) = 0 := by
    intro m n hmn
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, refl_apply, if_pos rfl, if_neg hmn.symm]; ring
  have nP : ∀ m : Fin 3, ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x m * ev P ‖x‖)) = 1 := by
    intro m
    have h := (coord_sq (comb (mulL P P)) (pos_comb (pos_mulL hP hP)) m).2
    rw [← ep] at h
    have e3 : ∀ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x m * ev P ‖x‖)) =
        cst Np ^ 2 * (x m ^ 2 * ev (comb (mulL P P)) ‖x‖) := by
      intro x; rw [ev_comb, ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h, cst_sq pp]
    field_simp
  obtain ⟨ccA, hccA⟩ : ∃ c, c = cst N1 := ⟨_, rfl⟩
  obtain ⟨ccB, hccB⟩ : ∃ c, c = cst N2 := ⟨_, rfl⟩
  rw [← hccA, ← hccB]
  rw [← hccA] at nA oAB oBA
  rw [← hccB] at nB oAB oBA
  fin_cases k <;> fin_cases l
  · exact (nA).trans (if_pos rfl).symm
  · exact (oAB).trans (if_neg (by decide)).symm
  · exact (sp A ccA 0).trans (if_neg (by decide)).symm
  · exact (sp A ccA 1).trans (if_neg (by decide)).symm
  · exact (sp A ccA 2).trans (if_neg (by decide)).symm
  · exact (oBA).trans (if_neg (by decide)).symm
  · exact (nB).trans (if_pos rfl).symm
  · exact (sp B ccB 0).trans (if_neg (by decide)).symm
  · exact (sp B ccB 1).trans (if_neg (by decide)).symm
  · exact (sp B ccB 2).trans (if_neg (by decide)).symm
  · exact (ps A ccA 0).trans (if_neg (by decide)).symm
  · exact (ps B ccB 0).trans (if_neg (by decide)).symm
  · exact (nP 0).trans (if_pos rfl).symm
  · exact (pq 0 1 (by decide)).trans (if_neg (by decide)).symm
  · exact (pq 0 2 (by decide)).trans (if_neg (by decide)).symm
  · exact (ps A ccA 1).trans (if_neg (by decide)).symm
  · exact (ps B ccB 1).trans (if_neg (by decide)).symm
  · exact (pq 1 0 (by decide)).trans (if_neg (by decide)).symm
  · exact (nP 1).trans (if_pos rfl).symm
  · exact (pq 1 2 (by decide)).trans (if_neg (by decide)).symm
  · exact (ps A ccA 2).trans (if_neg (by decide)).symm
  · exact (ps B ccB 2).trans (if_neg (by decide)).symm
  · exact (pq 2 0 (by decide)).trans (if_neg (by decide)).symm
  · exact (pq 2 1 (by decide)).trans (if_neg (by decide)).symm
  · exact (nP 2).trans (if_pos rfl).symm

/-- one-electron energy, divided by two -/
def one (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  (I1 (shL 2 (comb (mulL (derL A) (derL A)))) / 2 - 9 * I1 (shL 1 (comb (mulL A A)))) / N1 +
  (I1 (shL 2 (comb (mulL (derL B) (derL B)))) / 2 - 9 * I1 (shL 1 (comb (mulL B B)))) / N2 +
  ((3 * I1 (shL 2 (comb (mulL P P))) + 2 * I1 (shL 2 (shL 1 (mulL P (derL P)))) +
    I1 (shL 2 (shL 2 (mulL (derL P) (derL P))))) / 2 - 9 * I1 (shL 2 (shL 1 (comb (mulL P P))))) / Np

lemma one_energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np) :
    ∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) = (one A B P N1 N2 Np : ℝ) := by
  have dA := rad _ (pos_comb (pos_mulL (pos_derL hA) (pos_derL hA)))
  have dB := rad _ (pos_comb (pos_mulL (pos_derL hB) (pos_derL hB)))
  have vA := rad_inv _ (pos_comb (pos_mulL hA hA))
  have vB := rad_inv _ (pos_comb (pos_mulL hB hB))
  have t1 := rad _ (pos_comb (pos_mulL hP hP))
  have t2 := rad _ (pos_shL 1 (pos_mulL hP (pos_derL hP)))
  have t3 := rad _ (pos_shL 2 (pos_mulL (pos_derL hP) (pos_derL hP)))
  have t4 := rad _ (pos_shL 1 (pos_comb (pos_mulL hP hP)))
  have tot := ((Ra.smul (cst N1 ^ 2 / 2) dA).add (Ra.smul (-9 * cst N1 ^ 2) vA)).add
    (((Ra.smul (cst N2 ^ 2 / 2) dB).add (Ra.smul (-9 * cst N2 ^ 2) vB)).add
    (((Ra.smul (3 * cst Np ^ 2 / 2) t1).add (Ra.smul (cst Np ^ 2) t2)).add
    ((Ra.smul (cst Np ^ 2 / 2) t3).add (Ra.smul (-9 * cst Np ^ 2) t4))))
  have e := tot.2
  have hv : ∀ v w : ℝ, v = w → (∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2)) = v →
      (∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2)) = w := fun v w h h' => h'.trans h
  refine hv _ _ ?_ (Eq.trans (integral_congr_ae ?_) e)
  · have q1 : (0 : ℝ) < N1 := by exact_mod_cast p1
    have q2 : (0 : ℝ) < N2 := by exact_mod_cast p2
    have qp : (0 : ℝ) < Np := by exact_mod_cast pp
    rw [cst_sq p1, cst_sq p2, cst_sq pp]
    unfold one
    push_cast
    field_simp
    ring
  · filter_upwards [ae_ne] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hs := sq_sum x
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, orb, gorb, gs, gp, Matrix.cons_val, ev_comb, ev_mulL, ev_shL]
    simp only [Fin.isValue, reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
    generalize ev A ‖x‖ = a
    generalize ev B ‖x‖ = b
    generalize ev P ‖x‖ = p
    generalize ev (derL A) ‖x‖ = a'
    generalize ev (derL B) ‖x‖ = b'
    generalize ev (derL P) ‖x‖ = p'
    generalize x 0 = x0 at *
    generalize x 1 = x1 at *
    generalize x 2 = x2 at *
    generalize ‖x‖ = r at *
    generalize cst N1 = c1
    generalize cst N2 = c2
    generalize cst Np = c3
    field_simp
    have h2 : x2 ^ 2 = r ^ 2 - x0 ^ 2 - x1 ^ 2 := by linarith
    have h4 : x2 ^ 4 = (r ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [← h2]; ring
    ring_nf
    simp only [h2, h4]
    ring

lemma one_int {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) (cA cB cP : ℝ) (k : Fin 5) :
    Integrable fun x => (∑ α, gorb A B P cA cB cP k α x ^ 2) / 2 - 9 / ‖x‖ * orb A B P cA cB cP k x ^ 2 := by
  refine Integrable.sub (Integrable.div_const (integrable_finsetSum _ fun α _ => ?_) _) ?_
  · have h := (orb_h1 hA hB hP zA zB zP cA cB cP k).2.1 α
    have h2 := (memLp_two_iff_integrable_sq_norm h.1).1 h
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2
  · have ss : ∀ (A : List T1) (_ : PosL A) (c : ℝ), Integrable fun x : E3 => 9 / ‖x‖ * (c * ev A ‖x‖) ^ 2 := by
      intro A hA c
      refine ((rad_inv _ (pos_mulL hA hA)).1.const_mul (9 * c ^ 2)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [ev_mulL]; ring
    have pq : ∀ (m : Fin 3), Integrable fun x : E3 => 9 / ‖x‖ * (cP * (x m * ev P ‖x‖)) ^ 2 := by
      intro m
      have hc : Measurable fun x : E3 => ev P ‖x‖ := ((ev_cont P).comp continuous_norm).measurable
      refine ((rad _ (pos_shL 1 (pos_mulL hP hP))).1.const_mul (9 * cP ^ 2)).mono (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, ev_mulL, abs_of_nonneg (by positivity),
        abs_of_nonneg (by have := norm_nonneg x; have := mul_self_nonneg (ev P ‖x‖); positivity)]
      by_cases hx : x = 0
      · subst hx; simp
      · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
        have h1 : x m ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (comp_le x m) 2
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        have h2 : 0 ≤ 9 * (cP * ev P ‖x‖) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    fin_cases k
    · exact ss A hA cA
    · exact ss B hB cB
    · exact pq 0
    · exact pq 1
    · exact pq 2

/-! ### The two-electron part -/

def rho (A B P : List T1) (N1 N2 Np : ℚ) : List T1 :=
  comb (scL (1 / N1) (comb (mulL A A)) ++ scL (1 / N2) (comb (mulL B B)) ++ scL (1 / Np) (shL 2 (comb (mulL P P))))
def KK (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  V (comb (mulL A A)) (comb (mulL A A)) 0 / (N1 * N1) + V (comb (mulL B B)) (comb (mulL B B)) 0 / (N2 * N2) +
  2 * V (mulL A B) (mulL A B) 0 / (N1 * N2) +
  (2 * V (shL 2 (mulL A P)) (mulL A P) 0 - V (mulL A P) (mulL A P) 1) / (N1 * Np) +
  (2 * V (shL 2 (mulL B P)) (mulL B P) 0 - V (mulL B P) (mulL B P) 1) / (N2 * Np) +
  (2 * V (shL 4 (comb (mulL P P))) (comb (mulL P P)) 0 + 2 * V (shL 2 (comb (mulL P P))) (shL 2 (comb (mulL P P))) 0 -
    4 * V (shL 2 (comb (mulL P P))) (comb (mulL P P)) 1 + V (comb (mulL P P)) (comb (mulL P P)) 2) / (4 * (Np * Np))
def Etot (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  2 * one A B P N1 N2 Np + V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2

lemma inner_eq (x y : E3) : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := by
  have h : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  rw [h, ← sq_sum x, ← sq_sum y]; ring

lemma two_energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np) :
    ∫ x, ∫ y, (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k y ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y) ^ 2) / dist x y =
      ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2 : ℚ) : ℝ) := by
  have hAA := pos_comb (pos_mulL hA hA)
  have hBB := pos_comb (pos_mulL hB hB)
  have hPP := pos_comb (pos_mulL hP hP)
  have hAB := pos_mulL hA hB
  have hAP := pos_mulL hA hP
  have hBP := pos_mulL hB hP
  have hR : PosL (rho A B P N1 N2 Np) :=
    pos_comb (pos_append (pos_append (pos_scL _ hAA) (pos_scL _ hBB)) (pos_scL _ (pos_shL 2 hPP)))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (4 * π) := ⟨_, rfl⟩
  have k2 : κ ^ 2 * (8 * π ^ 2) = 1 / 2 := by rw [hκ]; field_simp; norm_num
  have w0 := (pair_V _ _ hR hR 0 (by norm_num)).smul (2 * κ ^ 2)
  have w1 := (pair_V _ _ hAA hAA 0 (by norm_num)).smul (-(κ ^ 2 * ((N1 : ℝ)⁻¹ * (N1 : ℝ)⁻¹)))
  have w2 := (pair_V _ _ hBB hBB 0 (by norm_num)).smul (-(κ ^ 2 * ((N2 : ℝ)⁻¹ * (N2 : ℝ)⁻¹)))
  have w3 := (pair_V _ _ hAB hAB 0 (by norm_num)).smul (-(2 * κ ^ 2 * ((N1 : ℝ)⁻¹ * (N2 : ℝ)⁻¹)))
  have x1 := pair_V _ _ (pos_shL 2 hAP) hAP 0 (by norm_num)
  have w4 := ((x1.add x1.swap).add ((pair_V _ _ hAP hAP 1 (by norm_num)).smul (-1))).smul (-(κ ^ 2 * ((N1 : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have x2 := pair_V _ _ (pos_shL 2 hBP) hBP 0 (by norm_num)
  have w5 := ((x2.add x2.swap).add ((pair_V _ _ hBP hBP 1 (by norm_num)).smul (-1))).smul (-(κ ^ 2 * ((N2 : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have x3 := pair_V _ _ (pos_shL 4 hPP) hPP 0 (by norm_num)
  have x4 := pair_V _ _ (pos_shL 2 hPP) (pos_shL 2 hPP) 0 (by norm_num)
  have x5 := pair_V _ _ (pos_shL 2 hPP) hPP 1 (by norm_num)
  have x6 := pair_V _ _ hPP hPP 2 (by norm_num)
  have w6 := (((x3.add x3.swap).add (x4.smul 2)).add (((x5.add x5.swap).smul (-2)).add x6)).smul
    (-(κ ^ 2 / 4 * ((Np : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have tot := (((w0.add w1).add (w2.add w3)).add ((w4.add w5).add w6))
  have hRx : ∀ x : E3, ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2 = κ * ((N1 : ℝ)⁻¹ * ev A ‖x‖ ^ 2 +
      (N2 : ℝ)⁻¹ * ev B ‖x‖ ^ 2 + (Np : ℝ)⁻¹ * (‖x‖ ^ 2 * ev P ‖x‖ ^ 2)) := by
    intro x
    simp only [Fin.sum_univ_five, orb, Matrix.cons_val]
    have c1 := cst_sq p1
    have c2 := cst_sq p2
    have c3 := cst_sq pp
    rw [← hκ] at c1 c2 c3
    rw [← sq_sum x]
    linear_combination (ev A ‖x‖ ^ 2) * c1 + (ev B ‖x‖ ^ 2) * c2 + ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * ev P ‖x‖ ^ 2) * c3
  have hPx : ∀ x y : E3, ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y =
      κ * ((N1 : ℝ)⁻¹ * (ev A ‖x‖ * ev A ‖y‖) + (N2 : ℝ)⁻¹ * (ev B ‖x‖ * ev B ‖y‖) +
        (Np : ℝ)⁻¹ * ((‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 * (ev P ‖x‖ * ev P ‖y‖))) := by
    intro x y
    simp only [Fin.sum_univ_five, orb, Matrix.cons_val]
    have c1 := cst_sq p1
    have c2 := cst_sq p2
    have c3 := cst_sq pp
    rw [← hκ] at c1 c2 c3
    rw [← inner_eq x y]
    linear_combination (ev A ‖x‖ * ev A ‖y‖) * c1 + (ev B ‖x‖ * ev B ‖y‖) * c2 +
      ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (ev P ‖x‖ * ev P ‖y‖)) * c3
  have fin : Pair (fun z : E3 × E3 => (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.1 ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.2 ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.1 * orb A B P (cst N1) (cst N2) (cst Np) k z.2) ^ 2) / dist z.1 z.2)
      ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2 : ℚ) : ℝ) := by
    refine tot.congr (fun z => ?_) ?_
    · have hd : dist z.2 z.1 = dist z.1 z.2 := dist_comm _ _
      simp only [hRx, hPx, rho, ev_comb, ev_append, ev_scL, ev_mulL, ev_shL, hd]
      push_cast
      generalize ev A ‖z.1‖ = a
      generalize ev B ‖z.1‖ = b
      generalize ev P ‖z.1‖ = p
      generalize ev A ‖z.2‖ = a'
      generalize ev B ‖z.2‖ = b'
      generalize ev P ‖z.2‖ = p'
      generalize ‖z.1‖ = r
      generalize ‖z.2‖ = s
      generalize dist z.1 z.2 = w
      ring
    · unfold KK
      push_cast
      have k3 : κ ^ 2 * π ^ 2 = 1 / 16 := by linarith
      generalize ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 : ℚ) : ℝ) = v0
      generalize ((V (comb (mulL A A)) (comb (mulL A A)) 0 : ℚ) : ℝ) = v1
      generalize ((V (comb (mulL B B)) (comb (mulL B B)) 0 : ℚ) : ℝ) = v2
      generalize ((V (mulL A B) (mulL A B) 0 : ℚ) : ℝ) = v3
      generalize ((V (shL 2 (mulL A P)) (mulL A P) 0 : ℚ) : ℝ) = v4
      generalize ((V (mulL A P) (mulL A P) 1 : ℚ) : ℝ) = v5
      generalize ((V (shL 2 (mulL B P)) (mulL B P) 0 : ℚ) : ℝ) = v6
      generalize ((V (mulL B P) (mulL B P) 1 : ℚ) : ℝ) = v7
      generalize ((V (shL 4 (comb (mulL P P))) (comb (mulL P P)) 0 : ℚ) : ℝ) = v8
      generalize ((V (shL 2 (comb (mulL P P))) (shL 2 (comb (mulL P P))) 0 : ℚ) : ℝ) = v9
      generalize ((V (shL 2 (comb (mulL P P))) (comb (mulL P P)) 1 : ℚ) : ℝ) = v10
      generalize ((V (comb (mulL P P)) (comb (mulL P P)) 2 : ℚ) : ℝ) = v11
      simp only [div_eq_mul_inv, mul_inv]
      generalize (N1 : ℝ)⁻¹ = n1
      generalize (N2 : ℝ)⁻¹ = n2
      generalize (Np : ℝ)⁻¹ = n3
      have e : ∀ X : ℝ, X = 16 * (κ ^ 2 * π ^ 2) * X := fun X => by rw [k3]; ring
      rw [e (v0 - _)]
      ring
  rw [← fin.2]
  exact integral_integral (f := fun x y => (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k y ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y) ^ 2) / dist x y) fin.1

/-- energy of the closed shell built from three exponential lists -/
theorem energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) {N1 N2 Np : ℚ} (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np)
    (e1 : N1 = I1 (shL 2 (comb (mulL A A)))) (e2 : N2 = I1 (shL 2 (comb (mulL B B))))
    (ep : Np = I1 (shL 4 (comb (mulL P P))) / 3) (e12 : I1 (shL 2 (mulL A B)) = 0) :
    ∃ (φ : Fin 10 → E3 → Fin 2 → ℂ) (g : Fin 10 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      hfEnergy 9 φ g = (Etot A B P N1 N2 Np : ℝ) := by
  obtain ⟨φ, g, h1, h2⟩ := closed_shell (orb A B P (cst N1) (cst N2) (cst Np)) (gorb A B P (cst N1) (cst N2) (cst Np))
    (orb_h1 hA hB hP zA zB zP _ _ _) (orth hA hB hP p1 p2 pp e1 e2 ep e12) 9
    (one_int hA hB hP zA zB zP _ _ _)
  refine ⟨φ, g, h1, ?_⟩
  rw [h2, one_energy hA hB hP p1 p2 pp, two_energy hA hB hP p1 p2 pp]
  unfold Etot
  push_cast
  ring

/-! ### The numbers -/

def s1 : List T1 := [(-1/10000, 0, 14/10), (3/5000, 0, 21/10), (129/5000, 0, 57/10), (1, 0, 85/10), (1147/10000, 0, 144/10)]
def s2 : List T1 := [(-527/5000, 0, 14/10), (-1601/5000, 0, 21/10), (60925043866430663548019065995447008813667824879491117913/60934828111562405867704759159038321401918744340480000000, 0, 57/10), (251/2000, 0, 85/10), (379/5000, 0, 144/10)]
def s3 : List T1 := [(297/10000, 0, 1), (307/1000, 0, 2), (1, 0, 39/10), (3523/10000, 0, 81/10)]
def M1 : ℚ := I1 (shL 2 (comb (mulL s1 s1)))
def M2 : ℚ := I1 (shL 2 (comb (mulL s2 s2)))
def Mp : ℚ := I1 (shL 4 (comb (mulL s3 s3))) / 3
theorem orth12 : I1 (shL 2 (mulL s1 s2)) = 0 := by decide +kernel
theorem M1_pos : 0 < M1 := by decide +kernel
theorem M2_pos : 0 < M2 := by decide +kernel
theorem Mp_pos : 0 < Mp := by decide +kernel
theorem Etot_le : Etot s1 s2 s3 M1 M2 Mp ≤ -994593 / 10000 := by decide +kernel
theorem pos1 : PosL s1 := by unfold PosL; decide +kernel
theorem pos2 : PosL s2 := by unfold PosL; decide +kernel
theorem pos3 : PosL s3 := by unfold PosL; decide +kernel
theorem pow1 : Pow0 s1 := by unfold Pow0; decide +kernel
theorem pow2 : Pow0 s2 := by unfold Pow0; decide +kernel
theorem pow3 : Pow0 s3 := by unfold Pow0; decide +kernel
end HF

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H2 := by
  obtain ⟨φ, g, h1, h2⟩ := HF.energy HF.pos1 HF.pos2 HF.pos3 HF.pow1 HF.pow2 HF.pow3 HF.M1_pos HF.M2_pos HF.Mp_pos
    rfl rfl rfl HF.orth12
  refine ⟨φ, g, h1, ?_⟩
  rw [h2]
  have := (Rat.cast_le (K := ℝ)).2 HF.Etot_le
  refine this.trans (le_of_eq ?_)
  push_cast
  ring
