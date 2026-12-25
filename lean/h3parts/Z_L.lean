import Z_A
import Y_E
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e sq_int mul_int)

lemma c1_h1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (s : HasCompactSupport F) : IsH1 F (pd F) := by
  have cd : ∀ {ψ : E3 → ℂ}, ContDiff ℝ 1 ψ → ∀ α : Fin 3, Continuous (pd ψ α) := fun h α =>
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : ∀ {ψ : E3 → ℂ}, HasCompactSupport ψ → ∀ α : Fin 3, HasCompactSupport (pd ψ α) := fun h α =>
    (h.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (e α)) rfl
  refine ⟨c.continuous.memLp_of_hasCompactSupport s, fun α => (cd c α).memLp_of_hasCompactSupport (sd s α), ?_⟩
  intro ψ hψ hc α
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((cd c α).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((c.continuous.mul (cd hψ α)).integrable_of_hasCompactSupport s.mul_right)
    ((c.continuous.mul hψ.continuous).integrable_of_hasCompactSupport s.mul_right)
    (fun x _ => (c.differentiable one_ne_zero) x) fun x _ => (hψ.differentiable one_ne_zero) x

/-- a.e. convergence without excess mass is convergence in `L²` -/
lemma l2_lim {F : ℕ → E3 → ℂ} {f : E3 → ℂ} (m : ∀ n, MemLp (F n) 2) (h : MemLp f 2)
    (ae : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (le : ∀ n, ∫ x, ‖F n x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2) :
    Tendsto (fun n => ∫ x, ‖F n x - f x‖ ^ 2) atTop (𝓝 0) := by
  have i1 := fun n => sq_int (m n)
  have i2 := sq_int h
  have i3 : ∀ n, Integrable fun x => ‖F n x - f x‖ ^ 2 := fun n => sq_int ((m n).sub h)
  have s := scheffe i1 i2 (fun _ _ => by positivity) (fun _ => by positivity) (by
    filter_upwards [ae] with x hx; exact (hx.norm).pow 2) le
  have t : Tendsto (fun n => ∫ x, min (‖F n x - f x‖ ^ 2) (4 * ‖f x‖ ^ 2)) atTop (𝓝 (∫ x : E3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2) (fun n => ?_) (i2.const_mul 4) (fun n => ?_) ?_
    · exact ((i3 n).inf (i2.const_mul 4)).1
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_right _ _
    · filter_upwards [ae] with x hx
      have h1 : Tendsto (fun n => ‖F n x - f x‖ ^ 2) atTop (𝓝 0) := by
        have := ((hx.sub_const (f x)).norm).pow 2
        simpa using this
      have h2 := h1.min (tendsto_const_nhds (x := 4 * ‖f x‖ ^ 2))
      rwa [min_eq_left (by positivity : (0 : ℝ) ≤ 4 * ‖f x‖ ^ 2)] at h2
  rw [integral_zero] at t
  have u := t.add (s.const_mul 2)
  rw [mul_zero, add_zero] at u
  refine squeeze_zero (fun n => integral_nonneg fun x => by positivity) (fun n => ?_) u
  have j1 : Integrable fun x => min (‖F n x - f x‖ ^ 2) (4 * ‖f x‖ ^ 2) := (i3 n).inf (i2.const_mul 4)
  have j2 : Integrable fun x => 2 * |‖F n x‖ ^ 2 - ‖f x‖ ^ 2| := ((i1 n).sub i2).abs.const_mul 2
  rw [← integral_const_mul, ← integral_add j1 j2]
  refine integral_mono (i3 n) (j1.add j2) fun x => ?_
  show ‖F n x - f x‖ ^ 2 ≤ min (‖F n x - f x‖ ^ 2) (4 * ‖f x‖ ^ 2) + 2 * |‖F n x‖ ^ 2 - ‖f x‖ ^ 2|
  have k1 : ‖F n x - f x‖ ^ 2 ≤ 2 * ‖F n x‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
    have := norm_sub_le (F n x) (f x)
    nlinarith [sq_nonneg (‖F n x‖ - ‖f x‖), norm_nonneg (F n x - f x), norm_nonneg (F n x), norm_nonneg (f x)]
  rcases le_total (‖F n x - f x‖ ^ 2) (4 * ‖f x‖ ^ 2) with h | h
  · rw [min_eq_left h]; linarith [abs_nonneg (‖F n x‖ ^ 2 - ‖f x‖ ^ 2)]
  · rw [min_eq_right h]; linarith [le_abs_self (‖F n x‖ ^ 2 - ‖f x‖ ^ 2)]

/-- a smooth cut-off -/
noncomputable def chi : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
noncomputable def cu (n : ℕ) (x : E3) : ℝ := chi (((n : ℝ) + 1)⁻¹ • x)

lemma cu_c1 (n : ℕ) : ContDiff ℝ 1 (cu n) := chi.contDiff.comp (contDiff_const_smul _)
lemma cu_le (n : ℕ) (x : E3) : 0 ≤ cu n x ∧ cu n x ≤ 1 := ⟨chi.nonneg, chi.le_one⟩
lemma cu_supp (n : ℕ) : HasCompactSupport (cu n) :=
  chi.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (by positivity : (((n : ℝ) + 1)⁻¹) ≠ 0))
lemma cu_lim (x : E3) : Tendsto (fun n => cu n x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 ((0 : ℝ) • x)) :=
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)).smul_const x
  rw [zero_smul] at h1
  have h2 := (chi.continuous.tendsto (0 : E3)).comp h1
  have h3 : chi (0 : E3) = 1 := chi.one_of_mem_closedBall (by simp [chi])
  rwa [h3] at h2

lemma chi_grad : ∃ B, 0 ≤ B ∧ ∀ α x, |fderiv ℝ chi x (e α)| ≤ B := by
  obtain ⟨B, hB⟩ := (chi.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous ((chi.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun α x => ?_⟩
  refine ((fderiv ℝ chi x).le_opNorm _).trans ?_
  have : ‖e α‖ = 1 := by simp [e]
  rw [this, mul_one]; exact hB x

lemma cu_grad (n : ℕ) (α : Fin 3) (x : E3) : fderiv ℝ (cu n) x (e α) = ((n : ℝ) + 1)⁻¹ * fderiv ℝ chi (((n : ℝ) + 1)⁻¹ • x) (e α) := by
  have h1 : HasFDerivAt (fun x : E3 => ((n : ℝ) + 1)⁻¹ • x) (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹)
  have h2 := (((chi.contDiff (n := 1)).differentiable one_ne_zero) (((n : ℝ) + 1)⁻¹ • x)).hasFDerivAt.comp x h1
  have h3 : fderiv ℝ (cu n) x = _ := h2.fderiv
  rw [h3]; simp

/-- cutting off a `C¹` function -/
lemma cut_lim {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h0 : MemLp F 2) (h1 : ∀ α, MemLp (pd F α) 2) :
    (∀ n, ContDiff ℝ 1 fun x => (cu n x : ℂ) * F x) ∧ (∀ n, HasCompactSupport fun x => (cu n x : ℂ) * F x) ∧
      Tendsto (fun n => ∫ x, ‖(cu n x : ℂ) * F x - F x‖ ^ 2) atTop (𝓝 0) ∧
      ∀ α, Tendsto (fun n => ∫ x, ‖pd (fun x => (cu n x : ℂ) * F x) α x - pd F α x‖ ^ 2) atTop (𝓝 0) := by
  have cc : ∀ n, ContDiff ℝ 1 fun x => (cu n x : ℂ) := fun n => Complex.ofRealCLM.contDiff.comp (cu_c1 n)
  have c1 : ∀ n, ContDiff ℝ 1 fun x => (cu n x : ℂ) * F x := fun n => (cc n).mul c
  have key : ∀ {G : E3 → ℂ}, MemLp G 2 → Tendsto (fun n => ∫ x, ‖(cu n x : ℂ) * G x - G x‖ ^ 2) atTop (𝓝 0) := by
    intro G hG
    have h : Tendsto (fun n => ∫ x, ‖(cu n x : ℂ) * G x - G x‖ ^ 2) atTop (𝓝 (∫ x : E3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖ ^ 2) (fun n => ?_) (sq_int hG) (fun n => ?_) ?_
      · exact ((((cc n).continuous.aestronglyMeasurable.mul hG.1).sub hG.1).norm.pow 2)
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have e1 : (cu n x : ℂ) * G x - G x = ((cu n x - 1 : ℝ) : ℂ) * G x := by push_cast; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have := cu_le n x
        nlinarith [sq_nonneg ‖G x‖, mul_nonneg (mul_nonneg this.1 (by linarith : 0 ≤ 2 - cu n x)) (sq_nonneg ‖G x‖)]
      · refine Eventually.of_forall fun x => ?_
        have h2 : Tendsto (fun n => (cu n x : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (cu_lim x)
        have h3 := (((h2.mul_const (G x)).sub_const (G x)).norm).pow 2
        simpa using h3
    rwa [integral_zero] at h
  refine ⟨c1, fun n => ?_, key h0, fun α => ?_⟩
  · exact ((cu_supp n).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  · obtain ⟨B, hB0, hB⟩ := chi_grad
    have dd : ∀ n x, pd (fun x => (cu n x : ℂ) * F x) α x = (cu n x : ℂ) * pd F α x + ((fderiv ℝ (cu n) x (e α) : ℝ) : ℂ) * F x := by
      intro n x
      have h2 : HasFDerivAt (fun x => (cu n x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (cu n) x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x ((cu_c1 n).differentiable one_ne_zero x).hasFDerivAt
      have h3 := h2.mul (c.differentiable one_ne_zero x).hasFDerivAt
      have h4 : fderiv ℝ (fun x => (cu n x : ℂ) * F x) x = _ := h3.fderiv
      unfold pd
      rw [h4]
      simp [mul_comm]
    have i0 := sq_int h0
    have t1 := key (h1 α)
    have t2 : Tendsto (fun n : ℕ => 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ∫ x, ‖F x‖ ^ 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have := (((h.pow 2).mul_const (B ^ 2)).mul_const (∫ x, ‖F x‖ ^ 2)).const_mul 2
      simpa using this
    have t3 := (t1.const_mul 2).add t2
    rw [mul_zero, add_zero] at t3
    refine squeeze_zero (fun n => integral_nonneg fun x => by positivity) (fun n => ?_) t3
    have j1 : Integrable fun x => ‖(cu n x : ℂ) * pd F α x - pd F α x‖ ^ 2 := by
      have m1 : MemLp (fun x => (cu n x : ℂ) * pd F α x) 2 := by
        refine (h1 α).of_le_mul (c := 1) ((cc n).continuous.aestronglyMeasurable.mul (h1 α).1) (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cu_le n x).1]
        exact mul_le_mul_of_nonneg_right (cu_le n x).2 (norm_nonneg _)
      exact sq_int (m1.sub (h1 α))
    have j2 : Integrable fun x => (((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ‖F x‖ ^ 2 := i0.const_mul _
    have j3 : Integrable fun x => 2 * ‖(cu n x : ℂ) * pd F α x - pd F α x‖ ^ 2 + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ‖F x‖ ^ 2) :=
      (j1.const_mul 2).add (j2.const_mul 2)
    have e1 : (2 * ∫ x, ‖(cu n x : ℂ) * pd F α x - pd F α x‖ ^ 2) + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ∫ x, ‖F x‖ ^ 2) =
        ∫ x, (2 * ‖(cu n x : ℂ) * pd F α x - pd F α x‖ ^ 2 + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ‖F x‖ ^ 2)) := by
      rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul]
    rw [e1]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) j3 (Eventually.of_forall fun x => ?_)
    show ‖pd (fun x => (cu n x : ℂ) * F x) α x - pd F α x‖ ^ 2 ≤ 2 * ‖(cu n x : ℂ) * pd F α x - pd F α x‖ ^ 2 + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ‖F x‖ ^ 2)
    rw [dd]
    set a := (cu n x : ℂ) * pd F α x - pd F α x
    set b := ((fderiv ℝ (cu n) x (e α) : ℝ) : ℂ) * F x
    have e2 : (cu n x : ℂ) * pd F α x + b - pd F α x = a + b := by simp only [a]; ring
    rw [e2]
    have hb : ‖b‖ ^ 2 ≤ (((n : ℝ) + 1)⁻¹) ^ 2 * B ^ 2 * ‖F x‖ ^ 2 := by
      have : ‖b‖ ^ 2 = (fderiv ℝ (cu n) x (e α)) ^ 2 * ‖F x‖ ^ 2 := by
        simp only [b]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [this, cu_grad, mul_pow]
      have h4 : (fderiv ℝ chi (((n : ℝ) + 1)⁻¹ • x) (e α)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB α _) 2
      gcongr
    have := norm_add_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

/-- **`C¹` functions with compact support are dense in `H¹`.** -/
theorem dens {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : E3 → ℂ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ ∫ x, ‖F x - f x‖ ^ 2 ≤ ε ∧ ∀ α, ∫ x, ‖pd F α x - g α x‖ ^ 2 ≤ ε := by
  obtain ⟨F, c, m0, m1, ae0, ae1, n0, n1⟩ := approx2 h
  have t0 := l2_lim m0 h.1 ae0 n0
  have t1 := fun α => l2_lim (fun n => m1 n α) (h.2.1 α) (ae1 α) fun n => n1 n α
  have hε4 : 0 < ε / 4 := by positivity
  have ev : ∀ᶠ n in atTop, ∫ x, ‖F n x - f x‖ ^ 2 < ε / 4 ∧ ∀ α, ∫ x, ‖pd (F n) α x - g α x‖ ^ 2 < ε / 4 :=
    (t0.eventually_lt_const hε4).and (eventually_all.2 fun α => (t1 α).eventually_lt_const hε4)
  obtain ⟨n, a0, a1⟩ := ev.exists
  obtain ⟨d1, d2, d3, d4⟩ := cut_lim (c n) (m0 n) (m1 n)
  have ev2 : ∀ᶠ k in atTop, ∫ x, ‖(cu k x : ℂ) * F n x - F n x‖ ^ 2 < ε / 4 ∧
      ∀ α, ∫ x, ‖pd (fun x => (cu k x : ℂ) * F n x) α x - pd (F n) α x‖ ^ 2 < ε / 4 :=
    (d3.eventually_lt_const hε4).and (eventually_all.2 fun α => (d4 α).eventually_lt_const hε4)
  obtain ⟨k, b0, b1⟩ := ev2.exists
  have tri : ∀ {p q r : E3 → ℂ}, MemLp p 2 → MemLp q 2 → MemLp r 2 → ∫ x, ‖p x - q x‖ ^ 2 < ε / 4 → ∫ x, ‖q x - r x‖ ^ 2 < ε / 4 → ∫ x, ‖p x - r x‖ ^ 2 ≤ ε := by
    intro p q r hp hq hr h1 h2
    have i1 := (sq_int (hp.sub hq)).const_mul 2
    have i2 := (sq_int (hq.sub hr)).const_mul 2
    have : ∫ x, ‖p x - r x‖ ^ 2 ≤ ∫ x, (2 * ‖p x - q x‖ ^ 2 + 2 * ‖q x - r x‖ ^ 2) := by
      refine integral_mono (sq_int (hp.sub hr)) (i1.add i2) fun x => ?_
      show ‖p x - r x‖ ^ 2 ≤ 2 * ‖p x - q x‖ ^ 2 + 2 * ‖q x - r x‖ ^ 2
      have := norm_sub_le_norm_sub_add_norm_sub (p x) (q x) (r x)
      nlinarith [sq_nonneg (‖p x - q x‖ - ‖q x - r x‖), norm_nonneg (p x - r x), norm_nonneg (p x - q x), norm_nonneg (q x - r x)]
    have e1 : ∫ x, (2 * ‖p x - q x‖ ^ 2 + 2 * ‖q x - r x‖ ^ 2) = (2 * ∫ x, ‖p x - q x‖ ^ 2) + 2 * ∫ x, ‖q x - r x‖ ^ 2 := by
      have := integral_add i1 i2
      simp only [Pi.sub_apply, integral_const_mul] at this
      exact this
    linarith
  have hk := c1_h1 (d1 k) (d2 k)
  exact ⟨_, d1 k, d2 k, tri hk.1 (m0 n) h.1 b0 a0, fun α => tri (hk.2.1 α) (m1 n α) (h.2.1 α) (b1 α) (a1 α)⟩
end HR
#print axioms HR.dens
