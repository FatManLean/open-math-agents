import Z_Q
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### integrals over the sphere of functions of the third coordinate -/

lemma I_pow (k : ℕ) : Leg.I (Polynomial.X ^ k) = (1 - (-1) ^ (k + 1)) / (k + 1) := by
  simp only [Leg.I, Polynomial.eval_pow, Polynomial.eval_X, integral_pow, one_pow]

lemma sI_z (k : ℕ) : sI 0 0 k = 2 * Real.pi * Leg.I (Polynomial.X ^ k) ∧ sI 0 0 (k + 1) = 2 * Real.pi * Leg.I (Polynomial.X ^ (k + 1)) := by
  have sw : ∀ c, sI 0 0 c = sI c 0 0 := fun c => by rw [(sI_swap 0 0 c).2, (sI_swap 0 c 0).1]
  induction k with
  | zero =>
    constructor
    · rw [sI_zero, I_pow]; norm_num; ring
    · have h := sI_eq 1 0 0
      rw [show (1 : ℕ) = 0 + 1 from rfl, gm_rec 0] at h
      have h' := (mul_eq_zero.1 (h.trans (by simp))).resolve_right (rm_pos _).ne'
      rw [sw, I_pow, zero_add] at *
      rw [h']; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := sI_up k 0 0
    rw [show k + 1 + 1 = k + 2 from rfl, sw, h, ← sw, ih.1, I_pow, I_pow]
    have a1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have a3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have e : (-1 : ℝ) ^ (k + 2 + 1) = (-1) ^ (k + 1) := by rw [show k + 2 + 1 = (k + 1) + 2 from by omega, pow_add]; norm_num
    rw [e]; push_cast
    rw [show (k : ℝ) + 2 + 1 = k + 3 by ring]
    simp only [CharP.cast_eq_zero, add_zero]
    field_simp

/-- integral of a polynomial in the third coordinate -/
theorem int_zp (q : Polynomial ℝ) : ∫ ω, zp q ω.1 ∂sg = ((2 * Real.pi * Leg.I q : ℝ) : ℂ) := by
  have e : zp q = ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) • mon 0 0 k := by
    funext x
    rw [Finset.sum_apply, zp, Polynomial.eval_eq_sum_range]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [mon]
  have cm : ∀ k, Continuous (mon 0 0 k) := fun k => (vn_cont (mon_mem (le_refl (0 + 0 + k)))).continuous
  have l : ∫ ω, zp q ω.1 ∂sg = ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) * (sI 0 0 k : ℂ) := by
    rw [e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun k _ => (sg_int (cm k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, mon_int]
  have r : Leg.I q = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * Leg.I (Polynomial.X ^ k) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    simp only [Leg.I, Polynomial.eval_finset_sum]
    rw [intervalIntegral.integral_finset_sum fun k _ => (Polynomial.continuous _).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, intervalIntegral.integral_const_mul]
  rw [l, r, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [(sI_z k).1]; push_cast; ring

lemma yf_conj_mul (m : ℕ) (p q : Polynomial ℝ) {x : E3} (hx : ‖x‖ = 1) :
    conj (yf m p x) * yf m q x = zp ((1 - Polynomial.X ^ 2) ^ m * (p * q)) x := by
  have w : conj (ww x) * ww x = ((1 - x 2 ^ 2 : ℝ) : ℂ) := by
    have s := sph_sq hx
    simp only [xc] at s
    simp only [ww, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination s - (x 1 : ℂ) ^ 2 * Complex.I_sq
  simp only [yf, zp, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, Complex.conj_ofReal]
  rw [show conj (ww x) ^ m * ((p.eval (x 2) : ℝ) : ℂ) * (ww x ^ m * ((q.eval (x 2) : ℝ) : ℂ)) =
    (conj (ww x) * ww x) ^ m * (((p.eval (x 2) : ℝ) : ℂ) * ((q.eval (x 2) : ℝ) : ℂ)) by rw [mul_pow]; ring, w]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  push_cast; ring

lemma sphn (ω : sphere (0 : E3) 1) : ‖ω.1‖ = 1 := by simpa using ω.2

/-- products in the same sector -/
theorem ip_yf (m : ℕ) (p q : Polynomial ℝ) : ip (yf m p) (yf m q) = ((2 * Real.pi * Leg.I ((1 - Polynomial.X ^ 2) ^ m * (p * q)) : ℝ) : ℂ) := by
  rw [← int_zp]
  exact integral_congr_ae (Eventually.of_forall fun ω => yf_conj_mul m p q (sphn ω))

lemma La0_yf (m : ℕ) (q : Polynomial ℝ) : La 0 (yf m q) = (Complex.I * m) • yf m q := by
  funext x
  rw [yf, La_mul 0 (vn_cont (pow_mem ww_mem m)) (vn_cont (zp_mem q))]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, (La_wpow m x).1, (La_zp q x).1]; ring

/-- different sectors are orthogonal -/
theorem ip_yf_ne {m n : ℕ} (h : m ≠ n) (p q : Polynomial ℝ) : ip (yf m p) (yf n q) = 0 := by
  have hp := yf_mem m p; have hq := yf_mem n q
  have r := rot 0 (vn_mul (conj_mem hp) hq)
  rw [La_mul 0 (vn_cont (conj_mem hp)) (vn_cont hq), La_conj 0 (vn_cont hp), La0_yf, La0_yf] at r
  have e : ∀ x : E3, ((fun x => conj (((Complex.I * m) • yf m p) x)) * yf n q + (fun x => conj (yf m p x)) * ((Complex.I * n) • yf n q)) x =
      (Complex.I * ((n : ℂ) - m)) * (conj (yf m p x) * yf n q x) := fun x => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_natCast]; ring
  simp only [e] at r
  rw [integral_const_mul] at r
  refine (mul_eq_zero.1 r).resolve_left (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 ?_))
  exact_mod_cast h.symm

/-- conjugate sectors are orthogonal -/
theorem ip_yf_conj {m n : ℕ} (h : m + n ≠ 0) (p q : Polynomial ℝ) : ip (fun x => conj (yf m p x)) (yf n q) = 0 := by
  have hp := yf_mem m p; have hq := yf_mem n q
  have r := rot 0 (vn_mul hp hq)
  rw [La_mul 0 (vn_cont hp) (vn_cont hq), La0_yf, La0_yf] at r
  have e : ∀ x : E3, (((Complex.I * m) • yf m p) * yf n q + yf m p * ((Complex.I * n) • yf n q)) x = (Complex.I * ((m : ℂ) + n)) * (yf m p x * yf n q x) := fun x => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [e] at r
  rw [integral_const_mul] at r
  have z := (mul_eq_zero.1 r).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h))
  simpa only [ip, Complex.conj_conj] using z

/-! ### the harmonic functions of degree `l` in sector `m` -/

/-- `m`-th derivative of the Legendre polynomial -/
noncomputable def Pd (m l : ℕ) : Polynomial ℝ := derivative^[m] (Leg.P l)

lemma Pd_succ (m l : ℕ) : Pd (m + 1) l = derivative (Pd m l) := by rw [Pd, Function.iterate_succ_apply']; rfl

/-- the differential equation of the derivatives -/
lemma Pd_ode (m l : ℕ) : (1 - Polynomial.X ^ 2) * derivative (derivative (Pd m l)) - (2 * (m + 1) : ℕ) * (Polynomial.X * derivative (Pd m l)) -
    (m * (m + 1) : ℕ) * Pd m l = -((l * (l + 1) : ℕ) : Polynomial ℝ) * Pd m l := by
  induction m with
  | zero =>
    have h := Leg.ode l
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow] at h
    simp only [Pd, Function.iterate_zero, id_eq]
    push_cast at h ⊢
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat] at h
    linear_combination h
  | succ m ih =>
    have h := congrArg derivative ih
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_natCast, Polynomial.derivative_neg, ← Pd_succ] at h ⊢
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat] at h
    push_cast at h ⊢
    linear_combination h

/-- eigenfunctions of the angular Laplacian -/
theorem Lam_Y (m l : ℕ) {x : E3} (hx : ‖x‖ = 1) : Lam (yf m (Pd m l)) x = ((l * (l + 1) : ℕ) : ℂ) * yf m (Pd m l) x := by
  rw [Lam_yf m _ hx, Pd_ode]
  simp only [yf, zp, Pi.mul_apply, Pi.pow_apply, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast]
  push_cast; ring

/-- eigenfunctions of higher degree are orthogonal to low polynomials -/
theorem ip_low {f : E3 → ℂ} {N l : ℕ} (hf : f ∈ Vn N) (ev : ∀ x, ‖x‖ = 1 → Lam f x = ((l * (l + 1) : ℕ) : ℂ) * f x) :
    ∀ n, n < l → ∀ g ∈ Vn n, ip f g = 0 := by
  have cf := (vn_cont hf).continuous
  have step : ∀ {n : ℕ} {g g' : E3 → ℂ} {c : ℂ}, g ∈ Vn n → Continuous g' → (∀ x, ‖x‖ = 1 → Lam g x = c * g x + g' x) → ip f g' = 0 →
      ((l * (l + 1) : ℕ) : ℂ) ≠ c → ip f g = 0 := by
    intro n g g' c hg cg' hl h0 hc
    have cg := (vn_cont hg).continuous
    have a := lam_symm hf hg
    have b : ip f (Lam g) = c * ip f g + ip f g' := by
      rw [ip_congr_r (g' := c • g + g') (fun x hx => hl x hx), ip_add_r cf (continuous_const.smul cg) cg', ip_smul_r]
    have d : ip (Lam f) g = ((l * (l + 1) : ℕ) : ℂ) * ip f g := by
      rw [← ip_conj, ip_congr_r (g' := ((l * (l + 1) : ℕ) : ℂ) • f) (fun x hx => ev x hx), ip_smul_r, map_mul, ip_conj, Complex.conj_natCast]
    rw [b, d, h0, add_zero] at a
    have : (c - ((l * (l + 1) : ℕ) : ℂ)) * ip f g = 0 := by linear_combination a
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc.symm)
  intro n
  induction n with
  | zero =>
    intro hl g hg
    -- constants
    have g0 : ∀ x, ‖x‖ = 1 → Lam g x = 0 * g x + (0 : E3 → ℂ) x := by
      intro x hx
      refine Submodule.span_induction (p := fun g _ => Lam g x = 0 * g x + (0 : E3 → ℂ) x) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨a, b, c, h, rfl⟩
        obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
        rw [Lam_mon 0 0 0 hx]; simp
      · have := Lam_smul (0 : ℂ) hg x
        rw [zero_smul, zero_mul] at this; rw [this]; simp
      · intro f g hf hg h1 h2; rw [Lam_add hf hg, h1, h2]; simp
      · intro r f hf h; rw [Lam_smul r hf, h]; simp
    refine step hg continuous_zero g0 (by simp [ip]) ?_
    have : l * (l + 1) ≠ 0 := by positivity
    exact_mod_cast this
  | succ n ih =>
    intro hl g hg
    obtain ⟨g', hg', h⟩ := Lam_top hg
    refine step hg (vn_cont hg').continuous h (ih (by omega) g' hg') ?_
    have : l * (l + 1) ≠ (n + 1) * (n + 2) := by nlinarith
    exact_mod_cast this

end HR

#print axioms HR.int_zp
#print axioms HR.ip_yf_ne
#print axioms HR.Lam_Y
#print axioms HR.ip_low
