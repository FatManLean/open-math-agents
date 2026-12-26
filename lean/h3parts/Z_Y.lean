import Z_K
import Z_L
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e sq_int hardy)

/-! ### the fundamental solution of the Laplace operator -/

lemma cu_one (n : ℕ) {x : E3} (hx : ‖x‖ ≤ (n : ℝ) + 1) : cu n x = 1 := by
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine chi.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos p]
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ p, mul_one]; exact hx

lemma cuC_c1 (n : ℕ) : ContDiff ℝ 1 fun x => (cu n x : ℂ) := Complex.ofRealCLM.contDiff.comp (cu_c1 n)
lemma cuC_supp (n : ℕ) : HasCompactSupport fun x => (cu n x : ℂ) := (cu_supp n).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

/-- functions with a singularity `1/|x|²` and bounded support are integrable -/
lemma inv2_int {F : E3 → ℂ} {B : ℝ} (mF : AEStronglyMeasurable F volume) (n : ℕ) (h : ∀ x, ‖F x‖ ≤ B * ‖x‖⁻¹ ^ 2)
    (s : ∀ x, (n : ℝ) + 1 < ‖x‖ → F x = 0) : Integrable F := by
  have i := (hardy (c1_h1 (cuC_c1 n) (cuC_supp n)) 0).1
  have B0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (h (e 0))
    have e1 : ‖e 0‖ = 1 := by simp [e]
    rw [e1] at h1; simpa using h1
  refine (i.const_mul B).mono' mF (Eventually.of_forall fun x => ?_)
  by_cases hx : ‖x‖ ≤ (n : ℝ) + 1
  · have h1 := h x
    simp only [cu_one n hx, sub_zero, Complex.ofReal_one, norm_one, one_pow, one_div]
    rwa [inv_pow] at h1
  · rw [s x (not_le.1 hx), norm_zero]; positivity

lemma supp_nat {F : E3 → ℂ} (sF : HasCompactSupport F) : ∃ n : ℕ, ∀ x, (n : ℝ) + 1 < ‖x‖ → x ∉ tsupport F := by
  obtain ⟨R, hR⟩ := sF.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun x hx hs => ?_⟩
  have := mem_closedBall_zero_iff.1 (hR hs)
  linarith

lemma pd_zero {F : E3 → ℂ} {x : E3} (hx : x ∉ tsupport F) (α : Fin 3) : pd F α x = 0 := by
  have : fderiv ℝ F x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  unfold pd; rw [this]; rfl

lemma co_abs (x : E3) (α : Fin 3) : |x α| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x α
  rwa [Real.norm_eq_abs] at this

/-- the Coulomb field -/
noncomputable def cf (α : Fin 3) (x : E3) : ℝ := x α / ‖x‖ ^ 3

lemma cf_meas (α : Fin 3) : Measurable (cf α) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.measurable).div (measurable_norm.pow_const 3)

lemma cf_le (α : Fin 3) (x : E3) : |cf α x| ≤ ‖x‖⁻¹ ^ 2 := by
  unfold cf
  by_cases hx : ‖x‖ = 0
  · rw [hx]; simp
  · have p : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    rw [abs_div, abs_of_pos (pow_pos p 3), div_le_iff₀ (pow_pos p 3)]
    have : ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 3 = ‖x‖ := by field_simp
    rw [this]; exact co_abs x α

lemma sg_univ : (sg : Measure (sphere (0 : E3) 1)).real univ = 4 * Real.pi := by
  have h := sI_zero
  simpa [sI, rmon] using h

/-- `div (x/|x|³) = 4π δ₀` -/
theorem fund {h : E3 → ℂ} (ch : ContDiff ℝ 1 h) (sh : HasCompactSupport h) :
    ∫ x, ∑ α, (cf α x : ℂ) * pd h α x = -(4 * Real.pi) * h 0 := by
  obtain ⟨B, B0, hB⟩ := pd_bdd ch sh
  obtain ⟨n, hn⟩ := supp_nat sh
  set F : E3 → ℂ := fun x => ∑ α, (cf α x : ℂ) * pd h α x with hF
  have mF : AEStronglyMeasurable F volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun α _ => (Complex.measurable_ofReal.comp (cf_meas α)).aestronglyMeasurable.mul (pd_cont ch α).aestronglyMeasurable
  have iF : Integrable F := by
    refine inv2_int (B := 3 * B) mF n (fun x => ?_) fun x hx => ?_
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ α ∈ (Finset.univ : Finset (Fin 3)), ‖(cf α x : ℂ) * pd h α x‖ ≤ B * ‖x‖⁻¹ ^ 2 := fun α _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (hB α x) (cf_le α x) (abs_nonneg _) B0
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    · exact Finset.sum_eq_zero fun α _ => by rw [pd_zero (hn x hx), mul_zero]
  obtain ⟨p1, p2⟩ := polar iF
  have e1 : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ^ 2 * ∫ ω, F (r • ω.1) ∂sg = ip (fun _ => 1) (dR h r) := by
    intro r hr
    have r0 : (0 : ℝ) < r := hr
    unfold ip
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_one, one_mul, hF, dR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have nr : ‖r • ω.1‖ = r := by rw [norm_smul, sph_norm ω, mul_one, Real.norm_eq_abs, abs_of_pos r0]
    have : cf α (r • ω.1) = ω.1 α / r ^ 2 := by
      unfold cf; rw [nr]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
    rw [this]
    have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    push_cast; field_simp
  rw [p2, setIntegral_congr_fun measurableSet_Ioi e1]
  have cz : Continuous fun _ : E3 => (1 : ℂ) := continuous_const
  have der := fun r => ip_deriv ch sh cz r
  have lim : Tendsto (fun r => ip (fun _ => 1) (uR h r)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ((n : ℝ) + 1)] with r hr
    have r0 : 0 < r := lt_trans (by positivity) hr
    unfold ip uR
    symm
    rw [← integral_zero (sphere (0 : E3) 1) ℂ (μ := sg)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have nr : ‖r • ω.1‖ = r := by rw [norm_smul, sph_norm ω, mul_one, Real.norm_eq_abs, abs_of_pos r0]
    have : h (r • ω.1) = 0 := image_eq_zero_of_notMem_tsupport (hn _ (by rw [nr]; exact hr))
    simp [this]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (der 0).continuousAt.continuousWithinAt (fun r _ => der r)
    ((integrableOn_congr_fun e1 measurableSet_Ioi).1 p1) lim]
  have : ip (fun _ => 1) (uR h 0) = (4 * Real.pi : ℂ) * h 0 := by
    unfold ip uR
    simp only [zero_smul, map_one, one_mul, integral_const, sg_univ, Complex.real_smul]
    push_cast; ring
  rw [this]; ring

/-- regularised Coulomb kernel -/
noncomputable def rk (κ : ℝ) (x : E3) : ℝ := (√(‖x‖ ^ 2 + κ))⁻¹

lemma rk_deriv {κ : ℝ} (hκ : 0 < κ) (x : E3) (α : Fin 3) :
    DifferentiableAt ℝ (fun x => (rk κ x : ℂ)) x ∧ pd (fun x => (rk κ x : ℂ)) α x = ((-(x α) * rk κ x ^ 3 : ℝ) : ℂ) := by
  have p : 0 < ‖x‖ ^ 2 + κ := by positivity
  have h1 : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2 + κ) ((2 : ℝ) • innerSL ℝ x) x := by
    have := ((hasFDerivAt_id x).norm_sq).add_const κ
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 : HasDerivAt (fun t : ℝ => (√t)⁻¹) (-(1 / (2 * √(‖x‖ ^ 2 + κ))) / √(‖x‖ ^ 2 + κ) ^ 2) (‖x‖ ^ 2 + κ) :=
    (Real.hasDerivAt_sqrt p.ne').inv (Real.sqrt_pos.2 p).ne'
  have h3 := h2.comp_hasFDerivAt x h1
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp x h3
  refine ⟨h4.differentiableAt, ?_⟩
  have h5 : fderiv ℝ (fun x => (rk κ x : ℂ)) x = _ := h4.fderiv
  unfold pd
  rw [h5]
  have q := Real.sqrt_pos.2 p
  have ie : inner ℝ x (e α) = x α := by rw [EuclideanSpace.inner_single_right]; simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, ie, smul_eq_mul, Complex.ofRealCLM_apply, rk]
  congr 1
  field_simp

lemma rk_cont {κ : ℝ} (hκ : 0 < κ) : Continuous (rk κ) := by
  unfold rk
  refine Continuous.inv₀ (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)) fun x => ?_
  exact (Real.sqrt_pos.2 (by positivity)).ne'

lemma rk_le {κ : ℝ} (hκ : 0 < κ) {x : E3} (hx : x ≠ 0) : 0 ≤ rk κ x ∧ rk κ x ≤ ‖x‖⁻¹ := by
  have p : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
  unfold rk
  refine inv_anti₀ p ?_
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma rk_lim {x : E3} (hx : x ≠ 0) : Tendsto (fun n : ℕ => rk (1 / ((n : ℝ) + 1)) x) atTop (𝓝 ‖x‖⁻¹) := by
  have p : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖x‖ ^ 2 + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [add_zero, Real.sqrt_sq p.le] at h2
  exact h2.inv₀ p.ne'

/-- integration by parts against `1/|x|` -/
theorem ibp1 {h : E3 → ℂ} (ch : ContDiff ℝ 1 h) (sh : HasCompactSupport h) (α : Fin 3) :
    ∫ x, pd h α x * ((‖x‖⁻¹ : ℝ) : ℂ) = ∫ x, h x * (cf α x : ℂ) := by
  obtain ⟨B, B0, hB⟩ := pd_bdd ch sh
  obtain ⟨A, hA⟩ := sh.exists_bound_of_continuous ch.continuous
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨n, hn⟩ := supp_nat sh
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ : ∀ m, 0 < κ m := fun m => by show 0 < 1 / ((m : ℝ) + 1); positivity
  have ae0 : ∀ᵐ x : E3, x ≠ 0 := by
    have : (volume : Measure E3) {0} = 0 := measure_singleton _
    exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx => hx
  have sp : HasCompactSupport (pd h α) := (sh.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (e α)) rfl
  have cR : ∀ m, Continuous fun x => (rk (κ m) x : ℂ) := fun m => Complex.continuous_ofReal.comp (rk_cont (hκ m))
  have cD : ∀ m, Continuous fun x => ((-(x α) * rk (κ m) x ^ 3 : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.neg.mul ((rk_cont (hκ m)).pow 3))
  have step : ∀ m, ∫ x, pd h α x * (rk (κ m) x : ℂ) = ∫ x, h x * ((x α * rk (κ m) x ^ 3 : ℝ) : ℂ) := by
    intro m
    have k := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (f := h) (g := fun x => (rk (κ m) x : ℂ)) (v := e α)
      (((pd_cont ch α).mul (cR m)).integrable_of_hasCompactSupport sp.mul_right)
      (by
        have : (fun x => h x * fderiv ℝ (fun x => (rk (κ m) x : ℂ)) x (e α)) = fun x => h x * ((-(x α) * rk (κ m) x ^ 3 : ℝ) : ℂ) :=
          funext fun x => by rw [← (rk_deriv (hκ m) x α).2]
        rw [this]
        exact (ch.continuous.mul (cD m)).integrable_of_hasCompactSupport sh.mul_right)
      ((ch.continuous.mul (cR m)).integrable_of_hasCompactSupport sh.mul_right)
      (fun x _ => (ch.differentiable one_ne_zero) x) fun x _ => (rk_deriv (hκ m) x α).1
    have k1 : ∫ x, h x * fderiv ℝ (fun x => (rk (κ m) x : ℂ)) x (e α) = -∫ x, h x * ((x α * rk (κ m) x ^ 3 : ℝ) : ℂ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := (rk_deriv (hκ m) x α).2
      simp only [pd] at this ⊢
      rw [this]; push_cast; ring
    rw [k1] at k
    exact (neg_injective k).symm
  have l1 : Tendsto (fun m => ∫ x, pd h α x * (rk (κ m) x : ℂ)) atTop (𝓝 (∫ x, pd h α x * ((‖x‖⁻¹ : ℝ) : ℂ))) := by
    have ib : Integrable fun x : E3 => ‖pd h α x * ((‖x‖⁻¹ : ℝ) : ℂ)‖ := by
      refine (inv2_int (B := B * ((n : ℝ) + 1)) ?_ n (fun x => ?_) fun x hx => ?_).norm
      · exact (pd_cont ch α).aestronglyMeasurable.mul (Complex.measurable_ofReal.comp measurable_norm.inv).aestronglyMeasurable
      · by_cases hs : x ∈ tsupport h
        · have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
            by_contra hc; exact hn x (not_le.1 hc) hs
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)), mul_assoc]
          refine mul_le_mul (hB α x) ?_ (inv_nonneg.2 (norm_nonneg x)) B0
          by_cases h0 : ‖x‖ = 0
          · rw [h0]; simp
          · have p : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            rw [pow_two, ← mul_assoc]
            refine le_mul_of_one_le_left (inv_nonneg.2 p.le) ?_
            rw [← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact hx
        · rw [pd_zero hs, zero_mul, norm_zero]; positivity
      · rw [pd_zero (hn x hx), zero_mul]
    refine tendsto_integral_of_dominated_convergence _ (fun m => ((pd_cont ch α).mul (cR m)).aestronglyMeasurable) ib (fun m => ?_) ?_
    · filter_upwards [ae0] with x hx
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rk_le (hκ m) hx).1,
        abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))]
      exact mul_le_mul_of_nonneg_left (rk_le (hκ m) hx).2 (norm_nonneg _)
    · filter_upwards [ae0] with x hx
      exact ((Complex.continuous_ofReal.tendsto _).comp (rk_lim hx)).const_mul _
  have l2 : Tendsto (fun m => ∫ x, h x * ((x α * rk (κ m) x ^ 3 : ℝ) : ℂ)) atTop (𝓝 (∫ x, h x * (cf α x : ℂ))) := by
    have ib : Integrable fun x : E3 => (A : ℝ) * (‖(cu n x : ℂ)‖ ^ 2 / ‖x - 0‖ ^ 2) := ((hardy (c1_h1 (cuC_c1 n) (cuC_supp n)) 0).1).const_mul A
    have cx : Continuous fun x : E3 => x α := (EuclideanSpace.proj (𝕜 := ℝ) α).continuous
    refine tendsto_integral_of_dominated_convergence _
      (fun m => (ch.continuous.mul (Complex.continuous_ofReal.comp (cx.mul ((rk_cont (hκ m)).pow 3)))).aestronglyMeasurable) ib (fun m => ?_) ?_
    · filter_upwards [ae0] with x hx
      by_cases hs : x ∈ tsupport h
      · have hx1 : ‖x‖ ≤ (n : ℝ) + 1 := by
          by_contra hc; exact hn x (not_le.1 hc) hs
        have p : 0 < ‖x‖ := norm_pos_iff.2 hx
        obtain ⟨r0, r1⟩ := rk_le (hκ m) hx
        simp only [cu_one n hx1, sub_zero, Complex.ofReal_one, norm_one, one_pow, one_div]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg r0 3)]
        refine mul_le_mul (hA x) ?_ (by positivity) A0
        calc |x α| * rk (κ m) x ^ 3 ≤ ‖x‖ * ‖x‖⁻¹ ^ 3 := mul_le_mul (co_abs x α) (pow_le_pow_left₀ r0 r1 3) (by positivity) p.le
          _ = (‖x‖ ^ 2)⁻¹ := by field_simp
      · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, norm_zero]; positivity
    · filter_upwards [ae0] with x hx
      have p : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := ((rk_lim hx).pow 3).const_mul (x α)
      have : x α * ‖x‖⁻¹ ^ 3 = cf α x := by unfold cf; rw [inv_pow, div_eq_mul_inv]
      rw [this] at h1
      exact ((Complex.continuous_ofReal.tendsto _).comp h1).const_mul _
  exact tendsto_nhds_unique (l1.congr step) l2

end HR

#print axioms HR.fund
#print axioms HR.ibp1
