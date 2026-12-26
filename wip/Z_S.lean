import Z_R
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### norms -/

/-- integral over a sector -/
noncomputable def Im (m : ℕ) (p q : Polynomial ℝ) : ℝ := Leg.I ((1 - Polynomial.X ^ 2) ^ m * (p * q))

/-- integration by parts for the derivatives of the Legendre polynomials -/
lemma Im_step (m l : ℕ) (q : Polynomial ℝ) :
    Im (m + 1) (Pd (m + 1) l) (derivative q) = ((l * (l + 1) : ℕ) - (m * (m + 1) : ℕ) : ℝ) * Im m (Pd m l) q := by
  have h := Leg.I_der ((1 - Polynomial.X ^ 2) ^ (m + 1) * Pd (m + 1) l * q)
  have z : ((1 - Polynomial.X ^ 2) ^ (m + 1) * Pd (m + 1) l * q).eval 1 - ((1 - Polynomial.X ^ 2) ^ (m + 1) * Pd (m + 1) l * q).eval (-1) = 0 := by simp
  have o := Pd_ode m l
  rw [← Pd_succ, ← Pd_succ] at o
  have e : derivative ((1 - Polynomial.X ^ 2) ^ (m + 1) * Pd (m + 1) l * q) =
      (1 - Polynomial.X ^ 2) ^ (m + 1) * (Pd (m + 1) l * derivative q) -
        Polynomial.C ((l * (l + 1) : ℕ) - (m * (m + 1) : ℕ) : ℝ) * ((1 - Polynomial.X ^ 2) ^ m * (Pd m l * q)) := by
    have d1 : derivative ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (m + 1)) = (m + 1 : ℕ) * (1 - Polynomial.X ^ 2) ^ m * (-(2 * Polynomial.X)) := by
      rw [Polynomial.derivative_pow_succ]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat,
        zero_sub, Nat.cast_add, Nat.cast_one, map_add, map_one, Polynomial.C_eq_natCast]
      push_cast; ring
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, d1, ← Pd_succ]
    simp only [map_sub, Polynomial.C_eq_natCast, map_natCast]
    push_cast at o ⊢
    linear_combination ((1 - Polynomial.X ^ 2) ^ m * q) * o
  rw [z, e, Leg.I_sub, Leg.I_C] at h
  unfold Im
  linarith

lemma Im_pos {m : ℕ} {q : Polynomial ℝ} (hq : q ≠ 0) : 0 < Im m q q := by
  unfold Im Leg.I
  have c : Continuous fun z => ((1 - Polynomial.X ^ 2) ^ m * (q * q)).eval z := Polynomial.continuous _
  have nn : ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ ((1 - Polynomial.X ^ 2) ^ m * (q * q)).eval z := fun z hz => by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    exact mul_nonneg (pow_nonneg (by nlinarith [hz.1, hz.2]) _) (mul_self_nonneg _)
  -- a point where the polynomial does not vanish
  have fin : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m * (q * q)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ fun h => ?_) (mul_ne_zero hq hq)
    have := congrArg (Polynomial.eval 0) h
    simp at this
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioo (-1 : ℝ) 1, ((1 - Polynomial.X ^ 2) ^ m * (q * q)).eval z ≠ 0 := by
    by_contra k
    push_neg at k
    exact fin (Polynomial.eq_zero_of_infinite_isRoot _ ((Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz => k z hz))
  exact intervalIntegral.integral_pos (by norm_num) c.continuousOn (fun z hz => nn z (Ioc_subset_Icc_self hz))
    ⟨z, Ioo_subset_Icc_self hz, lt_of_le_of_ne (nn z (Ioo_subset_Icc_self hz)) hz0.symm⟩

/-! ### degrees -/

lemma P_deg (l : ℕ) : (Leg.P l).natDegree ≤ l ∧ (Leg.P l).coeff l ≠ 0 ∧ (Leg.P (l + 1)).natDegree ≤ l + 1 ∧ (Leg.P (l + 1)).coeff (l + 1) ≠ 0 := by
  induction l with
  | zero => simp [Leg.P]
  | succ l ih =>
    obtain ⟨h1, _, h3, h4⟩ := ih
    refine ⟨h3, h4, ?_, ?_⟩
    · rw [show l + 1 + 1 = l + 2 from rfl, Leg.P]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
        have := Polynomial.natDegree_X_le (R := ℝ); omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    · rw [show l + 1 + 1 = l + 2 from rfl, Leg.P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        show l + 2 = (l + 1) + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Leg.P l).natDegree < l + 1 + 1),
        mul_zero, sub_zero]
      exact mul_ne_zero (div_ne_zero (by positivity) (by positivity)) h4

lemma Pd_deg (m l : ℕ) : (Pd m l).natDegree ≤ l - m := by
  rw [Pd]
  exact (Polynomial.natDegree_iterate_derivative _ _).trans (Nat.sub_le_sub_right (P_deg l).1 m)

lemma Pd_top (m n : ℕ) : (Pd m (m + n)).coeff n ≠ 0 := by
  rw [Pd, Polynomial.coeff_iterate_derivative, nsmul_eq_mul, add_comm m n]
  refine mul_ne_zero ?_ (P_deg (n + m)).2.1
  exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'

lemma Pd_ne {m l : ℕ} (h : m ≤ l) : Pd m l ≠ 0 := fun k => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Pd_top m n (by rw [k]; simp)

/-- the derivatives of the Legendre polynomials span all polynomials -/
theorem Pd_span (m : ℕ) : ∀ (n : ℕ) (q : Polynomial ℝ), q.natDegree ≤ n → ∃ c : ℕ → ℝ, q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Pd m (m + k) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    have t := Pd_top m 0
    have d := Pd_deg m (m + 0)
    refine ⟨fun _ => q.coeff 0 / (Pd m (m + 0)).coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    have e1 := Polynomial.eq_C_of_natDegree_le_zero hq
    have e2 := Polynomial.eq_C_of_natDegree_le_zero (by omega : (Pd m (m + 0)).natDegree ≤ 0)
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [Polynomial.coeff_C_zero, ← Polynomial.C_mul, div_mul_cancel₀ _ t]
  | succ n ih =>
    intro q hq
    have t := Pd_top m (n + 1)
    have d := Pd_deg m (m + (n + 1))
    set a := q.coeff (n + 1) / (Pd m (m + (n + 1))).coeff (n + 1) with ha
    have hr : (q - Polynomial.C a * Pd m (m + (n + 1))).natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      · have : N = n + 1 := by omega
        rw [this, ha, div_mul_cancel₀ _ t, sub_self]
    obtain ⟨c, hc⟩ := ih _ hr
    refine ⟨fun k => if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ, if_pos rfl]
    have : ∑ k ∈ Finset.range (n + 1), Polynomial.C (if k = n + 1 then a else c k) * Pd m (m + k) = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Pd m (m + k) :=
      Finset.sum_congr rfl fun k hk => by rw [if_neg (by have := Finset.mem_range.1 hk; omega)]
    rw [this, ← hc]; ring

/-! ### the complete family -/

/-- normalised function of degree `l` in sector `m` -/
noncomputable def Yp (m l : ℕ) : E3 → ℂ := ((1 / Real.sqrt (2 * Real.pi * Im m (Pd m l) (Pd m l)) : ℝ) : ℂ) • yf m (Pd m l)

/-- index of the harmonics of degree at most `L`: degree, then sector `m = 0, …, l` or conjugate sector `m = 1, …, l` -/
abbrev Jx (L : ℕ) : Type := Σ l : Fin (L + 1), (Fin (l.1 + 1) ⊕ Fin l.1)

noncomputable def Yx (L : ℕ) : Jx L → E3 → ℂ
  | ⟨l, Sum.inl m⟩ => Yp m.1 l.1
  | ⟨l, Sum.inr m⟩ => fun x => conj (Yp (m.1 + 1) l.1 x)

/-- eigenvalue -/
def Lx (L : ℕ) (j : Jx L) : ℝ := (j.1.1 : ℝ) * (j.1.1 + 1)

lemma Yp_mem {m l : ℕ} (h : m ≤ l) : Yp m l ∈ Vn l :=
  Submodule.smul_mem _ _ (vn_mono (by have := Pd_deg m l; omega) (yf_mem m (Pd m l)))

lemma Im_orth {m k l : ℕ} (hk : m ≤ k) (hl : m ≤ l) (h : k ≠ l) : Im m (Pd m k) (Pd m l) = 0 := by
  have key : ∀ {k l : ℕ}, m ≤ k → m ≤ l → k < l → Im m (Pd m k) (Pd m l) = 0 := fun {k l} hk hl h => by
    have mk : yf m (Pd m k) ∈ Vn k := vn_mono (by have := Pd_deg m k; omega) (yf_mem m (Pd m k))
    have o := ip_low (yf_mem m (Pd m l)) (fun x hx => Lam_Y m l hx) k h _ mk
    rw [ip_yf] at o
    have o' : 2 * Real.pi * Leg.I ((1 - Polynomial.X ^ 2) ^ m * (Pd m l * Pd m k)) = 0 := by exact_mod_cast o
    have := (mul_eq_zero.1 o').resolve_left (by positivity)
    rw [Im, mul_comm (Pd m k)]; exact this
  rcases lt_or_gt_of_ne h with g | g
  · exact key hk hl g
  · have := key hl hk g
    rw [Im, mul_comm (Pd m k)]; exact this

lemma Yp_ip {m k l : ℕ} (hk : m ≤ k) (hl : m ≤ l) : ip (Yp m k) (Yp m l) = if k = l then 1 else 0 := by
  have sl : ∀ (c : ℂ) (f g : E3 → ℂ), ip (c • f) g = conj c * ip f g := fun c f g => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
  rw [Yp, Yp, sl, ip_smul_r, ip_yf, Complex.conj_ofReal]
  change ((_ : ℝ) : ℂ) * (((_ : ℝ) : ℂ) * ((2 * Real.pi * Im m (Pd m k) (Pd m l) : ℝ) : ℂ)) = _
  split_ifs with h
  · subst h
    have p : 0 < 2 * Real.pi * Im m (Pd m k) (Pd m k) := mul_pos (by positivity) (Im_pos (Pd_ne hk))
    norm_cast
    have := Real.mul_self_sqrt p.le
    have s := (Real.sqrt_pos.2 p).ne'
    field_simp
    rw [sq]; exact this.symm
  · rw [Im_orth hk hl h]; simp

end HR

#print axioms HR.Pd_span
#print axioms HR.Yp_ip
