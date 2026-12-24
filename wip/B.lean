import Mathlib
open MeasureTheory Set Real
open scoped Nat

namespace HF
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
        convert this using 1
        simp only [id]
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
        convert this using 1
        simp only [id, Nat.add_sub_cancel]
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
    ∫ s in Ioi (0 : ℝ), s ^ B * exp (-(β : ℝ) * s) * ∫ r in Ioi s, r ^ A * exp (-(α : ℝ) * r) =
      (T A α B β : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have e : ∫ s in Ioi (0 : ℝ), s ^ B * exp (-(β : ℝ) * s) * ∫ r in Ioi s, r ^ A * exp (-(α : ℝ) * r) =
      ∫ s in Ioi (0 : ℝ), ∑ i ∈ Finset.range (A + 1), (A ! / i ! : ℝ) / (α : ℝ) ^ (A - i + 1) *
        (s ^ (B + i) * exp (-((α : ℝ) + β) * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    simp only
    rw [int_Ioi_pow_exp A hα' (le_of_lt hs), U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -((α : ℝ) + β) * s = -(β : ℝ) * s + -(α : ℝ) * s by ring, exp_add, pow_add]
    ring
  rw [e, integral_finset_sum _ fun i _ => (integrable_pow_exp (B + i) (by positivity)).const_mul _]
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
end HF
