import V_H
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### the Coulomb kernel on a sphere: matrix elements and multipole tails -/

/-- the Coulomb kernel, extended continuously -/
noncomputable def Kc (r s : ℝ) (z : ℝ) : ℝ := (Leg.R r s (max (-1) (min z 1)))⁻¹

lemma R_symm (r s z : ℝ) : Leg.R r s z = Leg.R s r z := by unfold Leg.R; congr 1; ring

lemma clip_mem (z : ℝ) : max (-1) (min z 1) ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
lemma clip_eq {z : ℝ} (h : z ∈ Icc (-1 : ℝ) 1) : max (-1) (min z 1) = z := by rw [min_eq_left h.2, max_eq_right h.1]

lemma R_pos' {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) {z : ℝ} (hz : z ≤ 1) : 0 < Leg.R r s z := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Leg.R_pos hr h hz
  · rw [R_symm]; exact Leg.R_pos hs h hz

lemma Kc_cont {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) : Continuous (Kc r s) := by
  unfold Kc
  refine Continuous.inv₀ (Leg.R_cont.comp (continuous_const.max (continuous_id.min continuous_const))) fun z => ?_
  exact (R_pos' hr hs h (clip_mem z).2).ne'

lemma Kc_eq {r s z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : Kc r s z = (Leg.R r s z)⁻¹ := by unfold Kc; rw [clip_eq hz]

/-- radial multipole functions -/
noncomputable def mu (r s : ℝ) (k : ℕ) : ℝ := min r s ^ k / max r s ^ (k + 1)

lemma Kc_mom {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) (k : ℕ) : ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * Kc r s z = 2 / (2 * k + 1) * mu r s k := by
  have e : ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * Kc r s z = Leg.M r s k := by
    unfold Leg.M
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    simp only; rw [Kc_eq hz]
  rw [e, mu]
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact (Leg.M_eq hr h k).1
  · rw [min_eq_right h.le, max_eq_left h.le]
    have : Leg.M r s k = Leg.M s r k := by unfold Leg.M; simp only [R_symm r s]
    rw [this]; exact (Leg.M_eq hs h k).1

/-- Legendre partial sum -/
noncomputable def lS (g : ℝ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N, Polynomial.C ((2 * k + 1) / 2 * ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z) * Leg.P k

lemma lS_deg (g : ℝ → ℝ) (N : ℕ) : (lS g (N + 1)).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((P_deg k).1.trans ?_)
  have := Finset.mem_range.1 hk; omega

section
variable {g : ℝ → ℝ} (cg : Continuous g)
include cg

/-- the remainder is orthogonal to the polynomials of low degree -/
lemma lS_orth {N k : ℕ} (hk : k < N) : ∫ z in (-1 : ℝ)..1, (g z - (lS g N).eval z) * (Leg.P k).eval z = 0 := by
  have i1 : IntervalIntegrable (fun z => (Leg.P k).eval z * g z) volume (-1) 1 := ((Leg.P k).continuous.mul cg).intervalIntegrable _ _
  have e : ∫ z in (-1 : ℝ)..1, (g z - (lS g N).eval z) * (Leg.P k).eval z =
      (∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z) - Leg.I (lS g N * Leg.P k) := by
    unfold Leg.I
    rw [← intervalIntegral.integral_sub i1 ((lS g N * Leg.P k).continuous.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [Polynomial.eval_mul]; ring
  have s : Leg.I (lS g N * Leg.P k) = ∑ j ∈ Finset.range N, ((2 * j + 1) / 2 * ∫ z in (-1 : ℝ)..1, (Leg.P j).eval z * g z) * Leg.I (Leg.P j * Leg.P k) := by
    unfold lS
    rw [Finset.sum_mul]
    have : ∀ t : Finset ℕ, Leg.I (∑ j ∈ t, Polynomial.C ((2 * j + 1) / 2 * ∫ z in (-1 : ℝ)..1, (Leg.P j).eval z * g z) * Leg.P j * Leg.P k) =
        ∑ j ∈ t, ((2 * j + 1) / 2 * ∫ z in (-1 : ℝ)..1, (Leg.P j).eval z * g z) * Leg.I (Leg.P j * Leg.P k) := fun t => by
      induction t using Finset.induction_on with
      | empty => simp [Leg.I]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Leg.I_add, ih, mul_assoc, Leg.I_C]
    exact this _
  rw [e, s, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hj => by rw [Leg.orth hj, mul_zero], Leg.nrm]
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- best approximation -/
lemma lS_best {N : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ N) :
    ∫ z in (-1 : ℝ)..1, (g z - (lS g (N + 1)).eval z) ^ 2 ≤ ∫ z in (-1 : ℝ)..1, (g z - p.eval z) ^ 2 := by
  have cd : Continuous fun z => g z - (lS g (N + 1)).eval z := cg.sub (lS g (N + 1)).continuous
  obtain ⟨c, hc⟩ := Pd_span 0 N (lS g (N + 1) - p) ((Polynomial.natDegree_sub_le _ _).trans (max_le (lS_deg g N) hp))
  have o : ∫ z in (-1 : ℝ)..1, (g z - (lS g (N + 1)).eval z) * (lS g (N + 1) - p).eval z = 0 := by
    rw [hc]
    have e : ∀ z, (g z - (lS g (N + 1)).eval z) * (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Pd 0 (0 + k)).eval z =
        ∑ k ∈ Finset.range (N + 1), c k * ((g z - (lS g (N + 1)).eval z) * (Leg.P k).eval z) := fun z => by
      rw [Polynomial.eval_finset_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pd, Function.iterate_zero, id, zero_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    simp only [e]
    rw [intervalIntegral.integral_finset_sum fun k _ => ((cd.mul (Leg.P k).continuous).intervalIntegrable _ _).const_mul _]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [intervalIntegral.integral_const_mul, lS_orth cg (Finset.mem_range.1 hk), mul_zero]
  have e : ∀ z, (g z - p.eval z) ^ 2 = (g z - (lS g (N + 1)).eval z) ^ 2 + (2 * ((g z - (lS g (N + 1)).eval z) * (lS g (N + 1) - p).eval z) + ((lS g (N + 1) - p).eval z) ^ 2) := fun z => by
    rw [Polynomial.eval_sub]; ring
  have i1 : IntervalIntegrable (fun z => (g z - (lS g (N + 1)).eval z) ^ 2) volume (-1) 1 := (cd.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => 2 * ((g z - (lS g (N + 1)).eval z) * (lS g (N + 1) - p).eval z)) volume (-1) 1 :=
    ((cd.mul (Polynomial.continuous _)).intervalIntegrable _ _).const_mul 2
  have i3 : IntervalIntegrable (fun z => ((lS g (N + 1) - p).eval z) ^ 2) volume (-1) 1 := ((Polynomial.continuous _).pow 2).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_add i1 (i2.add i3), intervalIntegral.integral_add i2 i3, intervalIntegral.integral_const_mul, o, mul_zero, zero_add]
  have : 0 ≤ ∫ z in (-1 : ℝ)..1, ((lS g (N + 1) - p).eval z) ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun z _ => sq_nonneg _
  linarith

/-- **the remainder is bounded by the sum of the higher multipoles** -/
theorem leg_tail {N : ℕ} {B : ℝ} (hB : ∀ D, N ≤ D → ∑ k ∈ Finset.Ico N D, (2 * k + 1) / 2 * (∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z) ^ 2 ≤ B) :
    ∫ z in (-1 : ℝ)..1, (g z - (lS g N).eval z) ^ 2 ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ε)
  obtain ⟨p, hp⟩ := approx_poly (cg.continuousOn (s := Icc (-1 : ℝ) 1)) n
  set D := max N (p.natDegree + 1) with hD
  have b := lS_best cg (N := max N p.natDegree) (p := p) (le_max_right _ _)
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have small : ∫ z in (-1 : ℝ)..1, (g z - p.eval z) ^ 2 ≤ ε := by
    have h := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (by norm_num) (((cg.sub p.continuous).pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 / ((n : ℝ) + 1)) ^ 2)) fun z hz => by
        have := (hp z hz).le
        rw [abs_sub_comm] at this
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine h.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one n0]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at hn
      rw [div_le_iff₀ n0]; nlinarith
    have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  have d1 := leg_defect cg N
  have d2 := leg_defect cg (max N p.natDegree + 1)
  have s := hB (max N p.natDegree + 1) (by omega)
  rw [Finset.sum_Ico_eq_sub _ (by omega : N ≤ max N p.natDegree + 1)] at s
  change ∫ z in (-1 : ℝ)..1, (g z - (lS g N).eval z) ^ 2 = _ at d1
  change ∫ z in (-1 : ℝ)..1, (g z - (lS g (max N p.natDegree + 1)).eval z) ^ 2 = _ at d2
  linarith
end

/-- tail of the multipole sum: finitely many terms and a geometric remainder -/
lemma geo_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) {N K : ℕ} (hNK : N ≤ K) (D : ℕ) (hD : N ≤ D) :
    ∑ k ∈ Finset.Ico N D, 2 / (2 * (k : ℝ) + 1) * q ^ k ≤ ∑ k ∈ Finset.Ico N K, 2 / (2 * (k : ℝ) + 1) * q ^ k + 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q)) := by
  have p1 : 0 < 1 - q := by linarith
  have nn : ∀ k : ℕ, 0 ≤ 2 / (2 * (k : ℝ) + 1) * q ^ k := fun k => by positivity
  have r0 : 0 ≤ 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q)) := by positivity
  rcases le_total D K with h | h
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (a := N) h) fun k _ _ => nn k
    linarith
  · rw [← Finset.sum_Ico_consecutive _ hNK h]
    have : ∑ k ∈ Finset.Ico K D, 2 / (2 * (k : ℝ) + 1) * q ^ k ≤ 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q)) := by
      have h2 : ∀ k ∈ Finset.Ico K D, 2 / (2 * (k : ℝ) + 1) * q ^ k ≤ 2 / (2 * (K : ℝ) + 1) * q ^ k := fun k hk => by
        have : (K : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 k)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [pow_add]
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 K)
      rw [← tsum_geometric_of_lt_one h0 h1]
      exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun k _ => pow_nonneg h0 k
    linarith

/-- **tail of the Coulomb kernel** -/
theorem K_tail {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) {N K : ℕ} (hNK : N ≤ K) {q : ℝ} (hq : q = (min r s / max r s) ^ 2) :
    ∫ z in (-1 : ℝ)..1, (Kc r s z - (lS (Kc r s) N).eval z) ^ 2 ≤
      1 / max r s ^ 2 * (∑ k ∈ Finset.Ico N K, 2 / (2 * (k : ℝ) + 1) * q ^ k + 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q))) := by
  have m0 : 0 < max r s := lt_max_of_lt_left hr
  have n0 : 0 < min r s := lt_min hr hs
  have lt : min r s / max r s < 1 := by
    rw [div_lt_one m0]
    rcases lt_or_gt_of_ne h with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q < 1 := by rw [hq]; exact pow_lt_one₀ (by positivity) lt (by norm_num)
  refine leg_tail (Kc_cont hr hs h) fun D hD => ?_
  have e : ∀ k : ℕ, (2 * (k : ℝ) + 1) / 2 * (∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * Kc r s z) ^ 2 = 1 / max r s ^ 2 * (2 / (2 * (k : ℝ) + 1) * q ^ k) := fun k => by
    rw [Kc_mom hr hs h, mu, hq]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have := m0.ne'
    rw [← pow_mul, div_pow, pow_succ]; field_simp
    ring
  simp only [e]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geo_tail q0 q1 hNK D hD) (by positivity)

/-- the integral of the squared kernel -/
lemma K_sq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) : ∫ z in (-1 : ℝ)..1, Kc r s z ^ 2 = 1 / (r * s) * Real.log ((r + s) / |r - s|) := by
  have rs : 0 < r * s := mul_pos hr hs
  have p : ∀ z : ℝ, z ≤ 1 → 0 < r ^ 2 + s ^ 2 - 2 * r * s * z := fun z hz => by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h)]
  have d : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun z => -(1 / (2 * r * s)) * Real.log (r ^ 2 + s ^ 2 - 2 * r * s * z)) (Kc r s z ^ 2) z := fun z hz => by
    rw [uIcc_of_le (by norm_num)] at hz
    have q := p z hz.2
    have h1 : HasDerivAt (fun z => r ^ 2 + s ^ 2 - 2 * r * s * z) (-(2 * r * s)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
    refine ((h1.log q.ne').const_mul _).congr_deriv ?_
    rw [Kc_eq hz, inv_pow, Leg.R, Real.sq_sqrt q.le]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (((Kc_cont hr hs h).pow 2).intervalIntegrable _ _)]
  have e1 : r ^ 2 + s ^ 2 - 2 * r * s * 1 = |r - s| ^ 2 := by rw [sq_abs]; ring
  have e2 : r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 := by ring
  rw [e1, e2, Real.log_pow, Real.log_pow, Real.log_div (by positivity) (abs_pos.2 (sub_ne_zero.2 h)).ne']
  push_cast
  field_simp; ring

/-- exact tail -/
theorem K_tail' {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) (N : ℕ) :
    ∫ z in (-1 : ℝ)..1, (Kc r s z - (lS (Kc r s) N).eval z) ^ 2 = 1 / (r * s) * Real.log ((r + s) / |r - s|) - ∑ k ∈ Finset.range N, 2 / (2 * (k : ℝ) + 1) * mu r s k ^ 2 := by
  have d1 := leg_defect (Kc_cont hr hs h) N
  change ∫ z in (-1 : ℝ)..1, (Kc r s z - (lS (Kc r s) N).eval z) ^ 2 = _ at d1
  rw [d1, K_sq hr hs h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Kc_mom hr hs h]
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- matrix elements in one sector -/
theorem me_Yp {g : ℝ → ℝ} (cg : Continuous g) (m k l : ℕ) : ip (Yp m k) (gz g * Yp m l) =
    ((1 / √(Im m (Pd m k) (Pd m k)) * (1 / √(Im m (Pd m l) (Pd m l))) * ∫ z in (-1 : ℝ)..1, ((1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l)).eval z * g z : ℝ) : ℂ) := by
  set a : ℝ := 1 / √(2 * Real.pi * Im m (Pd m k) (Pd m k)) with ha
  set b : ℝ := 1 / √(2 * Real.pi * Im m (Pd m l) (Pd m l)) with hb
  set q : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l) with hq
  have e : ip (Yp m k) (gz g * Yp m l) = ∫ ω, gz (fun z => a * b * (q.eval z * g z)) ω.1 ∂sg := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have := yf_conj_mul m (Pd m k) (Pd m l) (sphn ω)
    simp only [Yp, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, gz]
    rw [← ha, ← hb]
    have h2 : conj (yf m (Pd m k) ω.1) * yf m (Pd m l) ω.1 = ((q.eval (ω.1 2) : ℝ) : ℂ) := this
    push_cast
    linear_combination (a : ℂ) * b * (g (ω.1 2) : ℂ) * h2
  rw [e, int_gz (continuous_const.mul (q.continuous.mul cg)), intervalIntegral.integral_const_mul]
  congr 1
  have p2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : a = 1 / √(2 * Real.pi) * (1 / √(Im m (Pd m k) (Pd m k))) := by rw [ha, Real.sqrt_mul p2.le]; field_simp
  have h2 : b = 1 / √(2 * Real.pi) * (1 / √(Im m (Pd m l) (Pd m l))) := by rw [hb, Real.sqrt_mul p2.le]; field_simp
  have h3 : 1 / √(2 * Real.pi) * (1 / √(2 * Real.pi)) = 1 / (2 * Real.pi) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt p2.le]
  rw [h1, h2]
  calc _ = 2 * Real.pi * (1 / √(2 * Real.pi) * (1 / √(2 * Real.pi))) * (1 / √(Im m (Pd m k) (Pd m k)) * (1 / √(Im m (Pd m l) (Pd m l)))) *
        ∫ z in (-1 : ℝ)..1, q.eval z * g z := by ring
    _ = _ := by rw [h3]; field_simp

end HR

#print axioms HR.K_tail
#print axioms HR.K_tail'
#print axioms HR.me_Yp
