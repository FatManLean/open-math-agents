import Mathlib

/-! Legendre polynomials: recursion, differential equation, orthogonality, and the multipole integrals of the Coulomb kernel. -/

open Polynomial intervalIntegral

namespace Leg

/-- Legendre polynomials -/
noncomputable def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (((2 * n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (X * P (n + 1)) - C (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * P n

lemma P_rec (n : ℕ) : ((n : ℝ[X]) + 2) * P (n + 2) = (2 * n + 3) * (X * P (n + 1)) - (n + 1) * P n := by
  have h : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : ((n : ℝ[X]) + 2) = C ((n + 2 : ℕ) : ℝ) := by push_cast; simp
  have e1 : ((2 : ℝ[X]) * n + 3) = C ((2 * n + 3 : ℕ) : ℝ) := by push_cast; simp
  have e2 : ((n : ℝ[X]) + 1) = C ((n + 1 : ℕ) : ℝ) := by push_cast; simp
  rw [P, e, e1, e2, mul_sub, ← mul_assoc, ← mul_assoc (C _) (C _) (P n), ← C_mul, ← C_mul, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]

lemma cn (n : ℕ) : ((n : ℝ[X]) + 2) ≠ 0 := by
  have : ((n + 2 : ℕ) : ℝ[X]) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  simpa using this

lemma dP (n : ℕ) : derivative (P (n + 1)) = X * derivative (P n) + (n + 1) * P n ∧
    X * derivative (P (n + 1)) = derivative (P n) + (n + 1) * P (n + 1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have r := P_rec n
    have dr := congrArg derivative r
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_ofNat, derivative_one, derivative_X, zero_mul, add_zero,
      zero_add, one_mul, mul_zero] at dr
    have c := cn n
    have a : derivative (P (n + 2)) = X * derivative (P (n + 1)) + (n + 2) * P (n + 1) := by
      apply mul_left_cancel₀ c
      linear_combination dr - (n + 1 : ℝ[X]) * h2
    push_cast
    constructor
    · rw [show n + 1 + 1 = n + 2 from rfl, a]; ring
    · rw [show n + 1 + 1 = n + 2 from rfl]
      linear_combination X * a + X * h2 - h1 - r

/-- `P'_{n+2} - P'_n = (2n+3) P_{n+1}` -/
lemma dP_diff (n : ℕ) : derivative (P (n + 2)) - derivative (P n) = (2 * n + 3) * P (n + 1) := by
  have h1 := (dP (n + 1)).1; have h2 := (dP n).2
  push_cast at h1
  rw [show n + 1 + 1 = n + 2 from rfl] at h1
  linear_combination h1 + h2

/-- Legendre's differential equation -/
lemma ode (n : ℕ) : derivative ((1 - X ^ 2) * derivative (P n)) = -((n : ℝ[X]) * (n + 1)) * P n := by
  rcases n with _ | n
  · simp [P]
  · obtain ⟨h1, h2⟩ := dP n
    have e : (1 - X ^ 2) * derivative (P (n + 1)) = (n + 1) * (P n - X * P (n + 1)) := by linear_combination h1 - X * h2
    rw [e]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_one, derivative_X, zero_mul, add_zero, zero_add, one_mul]
    push_cast
    linear_combination (-(n : ℝ[X]) - 1) * h2

lemma P_one (n : ℕ) : (P n).eval 1 = 1 ∧ (P (n + 1)).eval 1 = 1 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := congrArg (eval 1) (P_rec n)
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_one, eval_X, ih.1, ih.2, mul_one, one_mul] at h
    have c : (n : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ c
    rw [show n + 1 + 1 = n + 2 from rfl]; linarith

lemma P_neg (n : ℕ) : (P n).eval (-1) = (-1) ^ n ∧ (P (n + 1)).eval (-1) = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := congrArg (eval (-1)) (P_rec n)
    simp only [eval_mul, eval_sub, eval_add, eval_natCast, eval_ofNat, eval_one, eval_X, ih.1, ih.2] at h
    have c : (n : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ c
    rw [show n + 1 + 1 = n + 2 from rfl, h, pow_succ, pow_succ]; ring

/-! ### integrals over [-1,1] -/

/-- integral of a polynomial -/
noncomputable def I (q : ℝ[X]) : ℝ := ∫ z in (-1 : ℝ)..1, q.eval z

lemma ii (q : ℝ[X]) : IntervalIntegrable (fun z => q.eval z) MeasureTheory.volume (-1) 1 := q.continuous.intervalIntegrable _ _

lemma I_add (p q : ℝ[X]) : I (p + q) = I p + I q := by simp only [I, eval_add]; exact integral_add (ii p) (ii q)
lemma I_sub (p q : ℝ[X]) : I (p - q) = I p - I q := by simp only [I, eval_sub]; exact integral_sub (ii p) (ii q)
lemma I_C (c : ℝ) (p : ℝ[X]) : I (C c * p) = c * I p := by simp only [I, eval_mul, eval_C]; exact integral_const_mul _ _
lemma I_nat (c : ℕ) (p : ℝ[X]) : I ((c : ℝ[X]) * p) = c * I p := by rw [← C_eq_natCast]; exact I_C _ _
lemma I_der (p : ℝ[X]) : I (derivative p) = p.eval 1 - p.eval (-1) :=
  integral_eq_sub_of_hasDerivAt (fun z _ => p.hasDerivAt z) (ii _)

/-- symmetric form of the Legendre operator -/
lemma I_sl (n : ℕ) (q : ℝ[X]) : ((n * (n + 1) : ℕ) : ℝ) * I (P n * q) = I ((1 - X ^ 2) * derivative (P n) * derivative q) := by
  have h := I_der ((1 - X ^ 2) * derivative (P n) * q)
  have z : ((1 - X ^ 2) * derivative (P n) * q).eval 1 - ((1 - X ^ 2) * derivative (P n) * q).eval (-1) = 0 := by simp
  rw [z, derivative_mul, ode, I_add] at h
  have e : -((n : ℝ[X]) * (n + 1)) * P n * q = C (-((n * (n + 1) : ℕ) : ℝ)) * (P n * q) := by push_cast; simp; ring
  rw [e, I_C] at h
  linarith

lemma orth {m n : ℕ} (h : m ≠ n) : I (P m * P n) = 0 := by
  have h1 := I_sl m (P n)
  have h2 := I_sl n (P m)
  rw [mul_comm (P n) (P m), show (1 - X ^ 2) * derivative (P n) * derivative (P m) = (1 - X ^ 2) * derivative (P m) * derivative (P n) by ring] at h2
  have e : (((m * (m + 1) : ℕ) : ℝ) - ((n * (n + 1) : ℕ) : ℝ)) * I (P m * P n) = 0 := by linarith
  rcases mul_eq_zero.1 e with k | k
  · exfalso
    have : m * (m + 1) = n * (n + 1) := by exact_mod_cast sub_eq_zero.1 k
    rcases lt_or_gt_of_ne h with l | l <;> nlinarith
  · exact k

lemma orth_der (n : ℕ) : ∀ k, (k < n + 1 → I (P (n) * derivative (P k)) = 0) ∧ (k + 1 < n + 1 → I (P n * derivative (P (k + 1))) = 0) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro _; simp [P, I]
    · intro h
      have : P n * derivative (P (0 + 1)) = P n * P 0 := by simp [P]
      rw [this]; exact orth (by omega)
  | succ k ih =>
    refine ⟨ih.2, fun h => ?_⟩
    have d := dP_diff k
    have e : P n * derivative (P (k + 1 + 1)) = P n * derivative (P k) + ((2 * k + 3 : ℕ) : ℝ[X]) * (P n * P (k + 1)) := by
      push_cast; rw [show k + 1 + 1 = k + 2 from rfl]; linear_combination P n * d
    rw [e, I_add, I_nat, ih.1 (by omega), orth (by omega : n ≠ k + 1)]; simp

lemma nrm (n : ℕ) : I (P n * P n) = 2 / (2 * n + 1) := by
  have pos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rcases n with _ | n
  · simp [P, I]; norm_num
  · have h := I_der (X * P (n + 1) * P (n + 1))
    have b1 := (P_one n).2; have b2 := (P_neg n).2
    have z : (X * P (n + 1) * P (n + 1)).eval 1 - (X * P (n + 1) * P (n + 1)).eval (-1) = 2 := by
      simp only [eval_mul, eval_X, b1, b2]
      have : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination this
    have e : derivative (X * P (n + 1) * P (n + 1)) = ((2 * n + 3 : ℕ) : ℝ[X]) * (P (n + 1) * P (n + 1)) + ((2 : ℕ) : ℝ[X]) * (P (n + 1) * derivative (P n)) := by
      simp only [derivative_mul, derivative_X, one_mul]
      push_cast
      linear_combination 2 * P (n + 1) * (dP n).2
    rw [z, e, I_add, I_nat, I_nat, (orth_der (n + 1) n).1 (by omega)] at h
    push_cast at h ⊢
    rw [eq_div_iff (by positivity)]
    linarith

/-! ### the Coulomb kernel -/

section coulomb
variable {r s : ℝ}

/-- distance between points at radii `r`, `s` with cosine `z` -/
noncomputable def R (r s z : ℝ) : ℝ := Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * z)

lemma arg_pos (hr : 0 < r) (hs : r < s) {z : ℝ} (hz : z ≤ 1) : 0 < r ^ 2 + s ^ 2 - 2 * r * s * z := by
  have h1 : 0 < r * s := mul_pos hr (hr.trans hs)
  nlinarith [sq_pos_of_pos (sub_pos.2 hs)]

lemma R_pos (hr : 0 < r) (hs : r < s) {z : ℝ} (hz : z ≤ 1) : 0 < R r s z := Real.sqrt_pos.2 (arg_pos hr hs hz)

lemma R_der (hr : 0 < r) (hs : r < s) {z : ℝ} (hz : z ≤ 1) : HasDerivAt (R r s) (-(r * s) / R r s z) z := by
  have h : HasDerivAt (fun z => r ^ 2 + s ^ 2 - 2 * r * s * z) (-(2 * r * s)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
  refine (h.sqrt (arg_pos hr hs hz).ne').congr_deriv ?_
  rw [R]; field_simp

lemma R_cont : Continuous (R r s) := by unfold R; fun_prop

lemma inv_cont (hr : 0 < r) (hs : r < s) : ContinuousOn (fun z => (R r s z)⁻¹) (Set.uIcc (-1) 1) := by
  rw [Set.uIcc_of_le (by norm_num)]
  exact R_cont.continuousOn.inv₀ fun z hz => (R_pos hr hs hz.2).ne'

/-- multipole integrals -/
noncomputable def M (r s : ℝ) (k : ℕ) : ℝ := ∫ z in (-1 : ℝ)..1, (P k).eval z * (R r s z)⁻¹

lemma int_inv (hr : 0 < r) (hs : r < s) (q : ℝ[X]) : IntervalIntegrable (fun z => q.eval z * (R r s z)⁻¹) MeasureTheory.volume (-1) 1 :=
  (q.continuous.continuousOn.mul (inv_cont hr hs)).intervalIntegrable

lemma int_mul (q : ℝ[X]) : IntervalIntegrable (fun z => q.eval z * R r s z) MeasureTheory.volume (-1) 1 :=
  (q.continuous.mul R_cont).intervalIntegrable _ _

lemma M_rec (hr : 0 < r) (hs : r < s) (k : ℕ) :
    ((k : ℝ) + 5 / 2) * M r s (k + 2) = (2 * k + 3) * ((r ^ 2 + s ^ 2) / (2 * r * s)) * M r s (k + 1) - (k + 1 / 2) * M r s k := by
  have hrs : 2 * r * s ≠ 0 := by have := mul_pos hr (hr.trans hs); positivity
  -- integration by parts
  have dz : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun z => ((P (k + 2) - P k).eval z) * R r s z)
      ((derivative (P (k + 2) - P k)).eval z * R r s z + (P (k + 2) - P k).eval z * (-(r * s) / R r s z)) z := fun z hz => by
    rw [Set.uIcc_of_le (by norm_num)] at hz
    exact ((P (k + 2) - P k).hasDerivAt z).mul (R_der hr hs hz.2)
  have i1 : IntervalIntegrable (fun z => (P (k + 2) - P k).eval z * (-(r * s) / R r s z)) MeasureTheory.volume (-1) 1 := by
    refine ((int_inv hr hs (P (k + 2) - P k)).const_mul (-(r * s))).congr ?_
    exact Filter.Eventually.of_forall fun z _ => by simp only [div_eq_mul_inv]; ring
  have parts := integral_eq_sub_of_hasDerivAt dz ((int_mul (derivative (P (k + 2) - P k))).add i1)
  have b0 : (P (k + 2) - P k).eval 1 = 0 := by rw [eval_sub, (P_one (k + 1)).2, (P_one k).1, sub_self]
  have b1 : (P (k + 2) - P k).eval (-1) = 0 := by rw [eval_sub, (P_neg (k + 1)).2, (P_neg k).1, pow_succ, pow_succ]; ring
  simp only [b0, b1, zero_mul, sub_self] at parts
  rw [integral_add (int_mul _) i1] at parts
  have e1 : ∫ z in (-1 : ℝ)..1, (P (k + 2) - P k).eval z * (-(r * s) / R r s z) = -(r * s) * (M r s (k + 2) - M r s k) := by
    rw [M, M, ← integral_sub (int_inv hr hs _) (int_inv hr hs _), ← integral_const_mul]
    exact integral_congr fun z _ => by simp only [eval_sub, div_eq_mul_inv]; ring
  have e2 : ∫ z in (-1 : ℝ)..1, (derivative (P (k + 2) - P k)).eval z * R r s z = (2 * k + 3) * ∫ z in (-1 : ℝ)..1, (P (k + 1)).eval z * R r s z := by
    rw [← integral_const_mul]
    refine integral_congr fun z _ => ?_
    have := congrArg (eval z) (dP_diff k)
    simp only [eval_sub, eval_mul, eval_add, eval_natCast, eval_ofNat] at this
    simp only [derivative_sub, eval_sub, this]; ring
  rw [e1, e2] at parts
  -- the recursion
  have e3 : ((k : ℝ) + 2) * M r s (k + 2) = (2 * k + 3) * (∫ z in (-1 : ℝ)..1, (X * P (k + 1)).eval z * (R r s z)⁻¹) - (k + 1) * M r s k := by
    rw [M, M, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((int_inv hr hs _).const_mul _) ((int_inv hr hs _).const_mul _)]
    refine integral_congr fun z _ => ?_
    have := congrArg (eval z) (P_rec k)
    simp only [eval_sub, eval_mul, eval_add, eval_natCast, eval_ofNat, eval_X, eval_one] at this ⊢
    linear_combination (R r s z)⁻¹ * this
  have e4 : (2 * r * s) * (∫ z in (-1 : ℝ)..1, (X * P (k + 1)).eval z * (R r s z)⁻¹) =
      (r ^ 2 + s ^ 2) * M r s (k + 1) - ∫ z in (-1 : ℝ)..1, (P (k + 1)).eval z * R r s z := by
    rw [M, ← integral_const_mul, ← integral_const_mul, ← integral_sub ((int_inv hr hs _).const_mul _) (int_mul _)]
    refine integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz
    have p := R_pos hr hs hz.2
    have q : R r s z ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * z := Real.sq_sqrt (arg_pos hr hs hz.2).le
    simp only [eval_mul, eval_X]
    field_simp
    linear_combination (P (k + 1)).eval z * q
  have e5 : (∫ z in (-1 : ℝ)..1, (X * P (k + 1)).eval z * (R r s z)⁻¹) =
      ((r ^ 2 + s ^ 2) * M r s (k + 1) - ∫ z in (-1 : ℝ)..1, (P (k + 1)).eval z * R r s z) / (2 * r * s) := by
    rw [eq_div_iff hrs, ← e4]; ring
  rw [e5] at e3
  have e6 : (2 * (k : ℝ) + 3) * (∫ z in (-1 : ℝ)..1, (P (k + 1)).eval z * R r s z) = r * s * (M r s (k + 2) - M r s k) := by linarith
  field_simp at e3 ⊢
  linarith

lemma M_zero (hr : 0 < r) (hs : r < s) : M r s 0 = 2 / s := by
  have s0 := hr.trans hs
  have h := integral_eq_sub_of_hasDerivAt (f := fun z => -(1 / (r * s)) * R r s z) (f' := fun z => (P 0).eval z * (R r s z)⁻¹) (a := -1) (b := 1)
    (fun z hz => by
      rw [Set.uIcc_of_le (by norm_num)] at hz
      refine ((R_der hr hs hz.2).const_mul _).congr_deriv ?_
      have := R_pos hr hs hz.2
      simp only [P, eval_one]; field_simp) (int_inv hr hs _)
  rw [M, h]
  have r1 : R r s 1 = s - r := by rw [R, show r ^ 2 + s ^ 2 - 2 * r * s * 1 = (s - r) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  have r2 : R r s (-1) = s + r := by rw [R, show r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (s + r) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  rw [r1, r2]; field_simp; ring

lemma M_one (hr : 0 < r) (hs : r < s) : M r s 1 = 2 / 3 * (r / s ^ 2) := by
  have s0 := hr.trans hs
  have r1 : R r s 1 = s - r := by rw [R, show r ^ 2 + s ^ 2 - 2 * r * s * 1 = (s - r) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  have r2 : R r s (-1) = s + r := by rw [R, show r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (s + r) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  -- antiderivative of z / R
  have h := integral_eq_sub_of_hasDerivAt
    (f := fun z => -((r ^ 2 + s ^ 2) / (2 * r * s) / (r * s)) * R r s z + 1 / (6 * r ^ 2 * s ^ 2) * R r s z ^ 3)
    (f' := fun z => (P 1).eval z * (R r s z)⁻¹) (a := -1) (b := 1)
    (fun z hz => by
      rw [Set.uIcc_of_le (by norm_num)] at hz
      have p := R_pos hr hs hz.2
      have q : R r s z ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * z := Real.sq_sqrt (arg_pos hr hs hz.2).le
      refine (((R_der hr hs hz.2).const_mul _).add (((R_der hr hs hz.2).pow 3).const_mul _)).congr_deriv ?_
      simp only [P, eval_X]
      field_simp
      norm_num
      linear_combination (-3 : ℝ) * q) (int_inv hr hs _)
  rw [M, h, r1, r2]; field_simp; ring

/-- **multipole integrals of the Coulomb kernel** -/
theorem M_eq (hr : 0 < r) (hs : r < s) (k : ℕ) : M r s k = 2 / (2 * k + 1) * (r ^ k / s ^ (k + 1)) ∧
    M r s (k + 1) = 2 / (2 * (k + 1 : ℕ) + 1) * (r ^ (k + 1) / s ^ (k + 2)) := by
  have s0 := hr.trans hs
  induction k with
  | zero =>
    refine ⟨by rw [M_zero hr hs]; norm_num; ring, ?_⟩
    rw [zero_add, M_one hr hs]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := M_rec hr hs k
    rw [ih.1, ih.2] at h
    have c : (k : ℝ) + 5 / 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ c
    rw [show k + 1 + 1 = k + 2 from rfl, h]
    push_cast
    have a1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have a2 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
    have a3 : 2 * ((k : ℝ) + 1 + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring

end coulomb

end Leg

#print axioms Leg.nrm
#print axioms Leg.M_eq
