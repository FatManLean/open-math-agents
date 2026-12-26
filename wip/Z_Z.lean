import Z_Y
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e sq_int hardy)

/-! ### the Coulomb potential of a `C¹` function with compact support -/

lemma li {k : E3 → ℝ} (mk : Measurable k) (h : ∀ n : ℕ, ∃ B, ∀ x, ‖x‖ ≤ (n : ℝ) + 1 → |k x| ≤ B * ‖x‖⁻¹ ^ 2) : LocallyIntegrable k := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have sub : K ⊆ closedBall (0 : E3) ((n : ℝ) + 1) := hR.trans (closedBall_subset_closedBall (by linarith))
  refine IntegrableOn.mono_set ?_ sub
  rw [← integrable_indicator_iff measurableSet_closedBall]
  obtain ⟨B, hB⟩ := h n
  have B0 : 0 ≤ B := by
    have e1 : ‖e 0‖ = 1 := by simp [e]
    have h1 := (abs_nonneg _).trans (hB (e 0) (by rw [e1]; linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [e1] at h1; simpa using h1
  have i := inv2_int (F := fun x => (((closedBall (0 : E3) ((n : ℝ) + 1)).indicator k x : ℝ) : ℂ)) (B := B)
    (Complex.measurable_ofReal.comp (mk.indicator measurableSet_closedBall)).aestronglyMeasurable n (fun x => ?_) fun x hx => ?_
  · exact i.re.congr (Eventually.of_forall fun x => by simp)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ closedBall (0 : E3) ((n : ℝ) + 1)
    · rw [indicator_of_mem hx]; exact hB x (mem_closedBall_zero_iff.1 hx)
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  · have hx : x ∉ closedBall (0 : E3) ((n : ℝ) + 1) := fun hc => absurd (mem_closedBall_zero_iff.1 hc) (not_le.2 hx)
    rw [indicator_of_notMem hx, Complex.ofReal_zero]

lemma li_inv : LocallyIntegrable fun x : E3 => ‖x‖⁻¹ := by
  refine li measurable_norm.inv fun n => ⟨(n : ℝ) + 1, fun x hx => ?_⟩
  rw [abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))]
  by_cases h0 : ‖x‖ = 0
  · rw [h0]; simp
  · have p : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [pow_two, ← mul_assoc]
    refine le_mul_of_one_le_left (inv_nonneg.2 p.le) ?_
    rw [← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact hx

lemma li_cf (α : Fin 3) : LocallyIntegrable (cf α) := li (cf_meas α) fun _ => ⟨1, fun x _ => by rw [one_mul]; exact cf_le α x⟩

/-- convolution of a real kernel with a complex function -/
noncomputable def cv (k : E3 → ℝ) (g : E3 → ℂ) : E3 → ℂ := MeasureTheory.convolution k g (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma cv_eq (k : E3 → ℝ) (g : E3 → ℂ) (x : E3) : cv k g x = ∫ t, k t • g (x - t) := rfl
lemma cv_eq' (k : E3 → ℝ) (g : E3 → ℂ) (x : E3) : cv k g x = ∫ t, k (x - t) • g t := convolution_eq_swap _

section
variable {k : E3 → ℝ} {g : E3 → ℂ} (hk : LocallyIntegrable k) (cg : ContDiff ℝ 1 g) (sg' : HasCompactSupport g)
include hk cg sg'

lemma cv_c1 : ContDiff ℝ 1 (cv k g) := sg'.contDiff_convolution_right (n := 1) _ hk cg

lemma cv_int (x : E3) : Integrable fun t => k t • g (x - t) := sg'.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hk cg.continuous x

lemma cv_int' (x : E3) : Integrable fun t => k (x - t) • g t := (cv_int hk cg sg' x).comp_sub_left x |>.congr (Eventually.of_forall fun t => by simp)

lemma cv_pd (α : Fin 3) (x : E3) : pd (cv k g) α x = ∫ t, k t • pd g α (x - t) := by
  have hd := sg'.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hk cg x
  have hd' : fderiv ℝ (cv k g) x = _ := hd.fderiv
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompR E3 (k t)) (fderiv ℝ g (x - t))) volume :=
    (sg'.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompR E3) hk (cg.continuous_fderiv one_ne_zero) x
  unfold pd
  rw [hd']
  change (∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompR E3 (k t)) (fderiv ℝ g (x - t))) (e α) = _
  rw [ContinuousLinearMap.integral_apply hint]
  rfl
end

/-- the potential and the field -/
noncomputable def Ph (g : E3 → ℂ) : E3 → ℂ := cv (fun x => ‖x‖⁻¹) g

section
variable {g : E3 → ℂ} (cg : ContDiff ℝ 1 g) (sg' : HasCompactSupport g)
include cg sg'

lemma refl_c1 (x : E3) : ContDiff ℝ 1 fun t => g (x - t) := cg.comp (contDiff_const.sub contDiff_id)
omit cg in
lemma refl_supp (x : E3) : HasCompactSupport fun t => g (x - t) := sg'.comp_homeomorph (Homeomorph.subLeft x)
omit sg' in
lemma refl_pd (x : E3) (α : Fin 3) (t : E3) : pd (fun t => g (x - t)) α t = -pd g α (x - t) := by
  have h1 : HasFDerivAt (fun t => x - t) (-(ContinuousLinearMap.id ℝ E3)) t := (hasFDerivAt_id t).const_sub x
  have h2 := ((cg.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t h1
  have h3 : fderiv ℝ (fun t => g (x - t)) t = _ := h2.fderiv
  unfold pd; rw [h3]; simp

lemma Ph_c1 : ContDiff ℝ 1 (Ph g) := cv_c1 li_inv cg sg'

lemma Ph_pd (α : Fin 3) (x : E3) : pd (Ph g) α x = -cv (cf α) g x := by
  rw [Ph, cv_pd li_inv cg sg', cv_eq]
  have h := ibp1 (refl_c1 cg sg' x) (refl_supp sg' x) α
  simp only [refl_pd cg] at h
  have e1 : ∫ t, ‖t‖⁻¹ • pd g α (x - t) = -∫ t, -pd g α (x - t) * ((‖t‖⁻¹ : ℝ) : ℂ) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [Complex.real_smul]; ring)
  rw [e1, h]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [Complex.real_smul]; ring)

/-- Gauss' law -/
lemma gauss (x : E3) : ∑ α, pd (cv (cf α) g) α x = 4 * Real.pi * g x := by
  have h := fund (refl_c1 cg sg' x) (refl_supp sg' x)
  simp only [refl_pd cg, sub_zero] at h
  simp only [cv_pd (li_cf _) cg sg']
  have cp : ∀ α, ContDiff ℝ 0 (pd g α) := fun α => contDiff_zero.2 (pd_cont cg α)
  have sp : ∀ α, HasCompactSupport (pd g α) := fun α => (sg'.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (e α)) rfl
  have ii : ∀ α, Integrable fun t => cf α t • pd g α (x - t) := fun α =>
    (sp α).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) (li_cf α) (pd_cont cg α) x
  rw [← integral_finsetSum _ fun α _ => ii α]
  have e1 : ∫ t, ∑ α, cf α t • pd g α (x - t) = -∫ t, ∑ α, (cf α t : ℂ) * -pd g α (x - t) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Complex.real_smul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [e1, h]; ring

/-- decay of the potential and of the field -/
lemma Ph_decay : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ (∀ x, (n : ℝ) + 1 ≤ ‖x‖ → ‖Ph g x‖ ≤ C * ‖x‖⁻¹ ∧ ∀ α, ‖pd (Ph g) α x‖ ≤ C * ‖x‖⁻¹ ^ 2) := by
  obtain ⟨n, hn⟩ := supp_nat sg'
  have ig : Integrable fun t => ‖g t‖ := (cg.continuous.integrable_of_hasCompactSupport sg').norm
  set G := ∫ t, ‖g t‖ with hG
  have G0 : 0 ≤ G := integral_nonneg fun t => norm_nonneg _
  refine ⟨4 * G, 2 * n + 1, by positivity, fun x hx => ?_⟩
  push_cast at hx
  have xp : 0 < ‖x‖ := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have far : ∀ t, g t ≠ 0 → ‖x‖ / 2 ≤ ‖x - t‖ := by
    intro t ht
    have h1 : ‖t‖ ≤ (n : ℝ) + 1 := by
      by_contra hc
      exact ht (image_eq_zero_of_notMem_tsupport (hn t (not_le.1 hc)))
    have h2 := norm_sub_norm_le x t
    linarith
  have gen : ∀ {k : E3 → ℝ} {c : ℝ}, (∀ t, g t ≠ 0 → |k (x - t)| ≤ c) → ‖cv k g x‖ ≤ c * G := by
    intro k c hc
    rw [cv_eq', hG, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (ig.const_mul c) (Eventually.of_forall fun t => ?_)
    by_cases ht : g t = 0
    · rw [ht, smul_zero, norm_zero, norm_zero, mul_zero]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _)
  constructor
  · have h := gen (k := fun x => ‖x‖⁻¹) (c := 2 * ‖x‖⁻¹) fun t ht => by
      have := far t ht
      have p : 0 < ‖x - t‖ := lt_of_lt_of_le (by positivity) this
      rw [abs_of_nonneg (inv_nonneg.2 p.le), inv_le_comm₀ p (by positivity), mul_inv, inv_inv]
      linarith
    refine h.trans ?_
    have := mul_nonneg (inv_nonneg.2 xp.le) G0
    nlinarith
  · intro α
    rw [Ph_pd cg sg', norm_neg]
    have h := gen (k := cf α) (c := 4 * ‖x‖⁻¹ ^ 2) fun t ht => by
      have := far t ht
      have p : 0 < ‖x - t‖ := lt_of_lt_of_le (by positivity) this
      refine (cf_le α (x - t)).trans ?_
      have h1 : ‖x - t‖⁻¹ ≤ 2 * ‖x‖⁻¹ := by
        rw [inv_le_comm₀ p (by positivity), mul_inv, inv_inv]; linarith
      calc ‖x - t‖⁻¹ ^ 2 ≤ (2 * ‖x‖⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 p.le) h1 2
        _ = 4 * ‖x‖⁻¹ ^ 2 := by ring
    refine h.trans (le_of_eq (by ring))

/-- energy identity with a cut-off -/
lemma en_cut (N : ℕ) : 4 * Real.pi * ∫ x, (cu N x : ℂ) * conj (Ph g x) * g x =
    ((∫ x, cu N x * ∑ α, ‖pd (Ph g) α x‖ ^ 2 : ℝ) : ℂ) + ∫ x, ∑ α, pd (fun x => (cu N x : ℂ)) α x * conj (Ph g x) * pd (Ph g) α x := by
  have cP := Ph_c1 cg sg'
  have cPc : ContDiff ℝ 1 fun x => conj (Ph g x) := Complex.conjCLE.contDiff.comp cP
  set v : E3 → ℂ := (fun x => (cu N x : ℂ)) * fun x => conj (Ph g x) with hv
  have cv1 : ContDiff ℝ 1 v := (cuC_c1 N).mul cPc
  have sv : HasCompactSupport v := (cuC_supp N).mul_right
  have cE : ∀ α, ContDiff ℝ 1 (cv (cf α) g) := fun α => cv_c1 (li_cf α) cg sg'
  have svp : ∀ α, HasCompactSupport (pd v α) := fun α => (sv.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (e α)) rfl
  have scp : ∀ α, HasCompactSupport (pd (fun x => (cu N x : ℂ)) α) := fun α => ((cuC_supp N).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (e α)) rfl
  have i1 : ∀ α, Integrable fun x => v x * pd (cv (cf α) g) α x := fun α => (cv1.continuous.mul (pd_cont (cE α) α)).integrable_of_hasCompactSupport sv.mul_right
  have i2 : ∀ α, Integrable fun x => pd v α x * cv (cf α) g x := fun α => ((pd_cont cv1 α).mul (cE α).continuous).integrable_of_hasCompactSupport (svp α).mul_right
  have k : ∀ α, ∫ x, v x * pd (cv (cf α) g) α x = -∫ x, pd v α x * cv (cf α) g x := fun α =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 α) (i1 α)
      ((cv1.continuous.mul (cE α).continuous).integrable_of_hasCompactSupport sv.mul_right)
      (fun x _ => (cv1.differentiable one_ne_zero) x) fun x _ => ((cE α).differentiable one_ne_zero) x
  have L : 4 * Real.pi * ∫ x, (cu N x : ℂ) * conj (Ph g x) * g x = ∑ α, ∫ x, v x * pd (cv (cf α) g) α x := by
    rw [← integral_finsetSum _ fun α _ => i1 α, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Finset.mul_sum, gauss cg sg' x]
    simp only [hv, Pi.mul_apply]; ring
  rw [L]
  have j1 : Integrable fun x => cu N x * ∑ α, ‖pd (Ph g) α x‖ ^ 2 :=
    ((cu_c1 N).continuous.mul (continuous_finsetSum _ fun α _ => (pd_cont cP α).norm.pow 2)).integrable_of_hasCompactSupport (cu_supp N).mul_right
  have j2 : Integrable fun x => ∑ α, pd (fun x => (cu N x : ℂ)) α x * conj (Ph g x) * pd (Ph g) α x :=
    integrable_finsetSum _ fun α _ => (((pd_cont (cuC_c1 N) α).mul cPc.continuous).mul (pd_cont cP α)).integrable_of_hasCompactSupport (scp α).mul_right.mul_right
  rw [← integral_complex_ofReal, ← integral_add j1.ofReal j2]
  simp only [k]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun α _ => i2 α, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : cv (cf α) g x = -pd (Ph g) α x := by rw [Ph_pd cg sg', neg_neg]
  have h2 : pd v α x = (cu N x : ℂ) * conj (pd (Ph g) α x) + conj (Ph g x) * pd (fun x => (cu N x : ℂ)) α x := by
    rw [hv, pd_mul (cuC_c1 N) cPc, pd_conj cP]
  have h3 : ((‖pd (Ph g) α x‖ : ℝ) : ℂ) ^ 2 = conj (pd (Ph g) α x) * pd (Ph g) α x := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h1, h2, h3]; ring

/-- **the field energy is at most `4π` times the Coulomb energy** -/
theorem en_le {ε : ℝ} (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N ≥ N0,
    ∫ x in closedBall (0 : E3) ((N : ℝ) + 1), ∑ α, ‖pd (Ph g) α x‖ ^ 2 ≤ 4 * Real.pi * (∫ x, conj (Ph g x) * g x).re + ε := by
  have cP := Ph_c1 cg sg'
  obtain ⟨C, n, C0, dec⟩ := Ph_decay cg sg'
  obtain ⟨m, hm⟩ := supp_nat sg'
  obtain ⟨B, B0, hB⟩ := chi_grad
  have cPc : Continuous fun x => conj (Ph g x) := Complex.continuous_conj.comp cP.continuous
  have gr : ∀ N α x, pd (fun x => (cu N x : ℂ)) α x = (((N : ℝ) + 1)⁻¹ * fderiv ℝ chi (((N : ℝ) + 1)⁻¹ • x) (e α) : ℝ) := by
    intro N α x
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x (((cu_c1 N).differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun x => (cu N x : ℂ)) x = _ := h
    unfold pd; rw [h', ← cu_grad]; rfl
  -- inside the ball the cut-off is constant
  have ins : ∀ N : ℕ, ∀ x : E3, ‖x‖ < (N : ℝ) + 1 → ∀ α, pd (fun x => (cu N x : ℂ)) α x = 0 := by
    intro N x hx α
    have : (fun x => (cu N x : ℂ)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
      rw [cu_one N (le_of_lt hz), Complex.ofReal_one]
    unfold pd; rw [this.fderiv_eq]; simp
  have out : ∀ N : ℕ, ∀ x : E3, 2 * ((N : ℝ) + 1) < ‖x‖ → ∀ α, pd (fun x => (cu N x : ℂ)) α x = 0 := by
    intro N x hx α
    have p : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have : (fun x => (cu N x : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
      have : cu N z = 0 := by
        refine chi.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos p]
        change (2 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ * ‖z‖
        rw [← div_eq_inv_mul, le_div_iff₀ p]; exact le_of_lt hz
      rw [this, Complex.ofReal_zero]
    unfold pd; rw [this.fderiv_eq]; simp
  have lim : Tendsto (fun N => ∫ x, ∑ α, pd (fun x => (cu (N + n) x : ℂ)) α x * conj (Ph g x) * pd (Ph g) α x) atTop (𝓝 0) := by
    have i4 : Integrable fun x : E3 => (1 + ‖x‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
    have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E3)) (F := fun N x => ∑ α, pd (fun x => (cu (N + n) x : ℂ)) α x * conj (Ph g x) * pd (Ph g) α x)
      (f := fun _ => 0) (fun x => (96 * B * C ^ 2) * (1 + ‖x‖) ^ (-(4 : ℝ)))
      (fun N => (continuous_finsetSum _ fun α _ => ((pd_cont (cuC_c1 (N + n)) α).mul cPc).mul (pd_cont cP α)).aestronglyMeasurable) (i4.const_mul _) (fun N => ?_) ?_
    · rwa [integral_zero] at h
    · refine Eventually.of_forall fun x => ?_
      have r0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      by_cases h1 : ‖x‖ < ((N + n : ℕ) : ℝ) + 1
      · rw [Finset.sum_eq_zero fun α _ => by rw [ins _ x h1, zero_mul, zero_mul], norm_zero]; positivity
      by_cases h2 : 2 * (((N + n : ℕ) : ℝ) + 1) < ‖x‖
      · rw [Finset.sum_eq_zero fun α _ => by rw [out _ x h2, zero_mul, zero_mul], norm_zero]; positivity
      rw [not_lt] at h1 h2
      have hnx : (n : ℝ) + 1 ≤ ‖x‖ := by push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) N]
      have x1 : 1 ≤ ‖x‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have xp : 0 < ‖x‖ := by linarith
      obtain ⟨d1, d2⟩ := dec x hnx
      have M0 : (0 : ℝ) < ((N + n : ℕ) : ℝ) + 1 := by positivity
      have d3 : ∀ α, ‖pd (fun x => (cu (N + n) x : ℂ)) α x‖ ≤ 2 * ‖x‖⁻¹ * B := fun α => by
        rw [gr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 M0.le)]
        refine mul_le_mul ?_ (hB α _) (abs_nonneg _) (by positivity)
        rw [inv_le_comm₀ M0 (by positivity), mul_inv, inv_inv]; linarith
      have t : ∀ α ∈ (Finset.univ : Finset (Fin 3)), ‖pd (fun x => (cu (N + n) x : ℂ)) α x * conj (Ph g x) * pd (Ph g) α x‖ ≤ 2 * B * C ^ 2 * ‖x‖⁻¹ ^ 4 := fun α _ => by
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        calc _ ≤ 2 * ‖x‖⁻¹ * B * (C * ‖x‖⁻¹) * (C * ‖x‖⁻¹ ^ 2) :=
              mul_le_mul (mul_le_mul (d3 α) d1 (norm_nonneg _) (by positivity)) (d2 α) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum t).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have q : ‖x‖⁻¹ ^ 4 ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        calc 1 * (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 := by rw [one_mul]; exact this
          _ = ((16 : ℝ)) * ‖x‖ ^ 4 := by ring
      have := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 6 * B * C ^ 2)
      rw [nsmul_eq_mul]; push_cast
      linarith
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop M] with N hN
      symm
      refine Finset.sum_eq_zero fun α _ => ?_
      have : ‖x‖ < ((N + n : ℕ) : ℝ) + 1 := by
        have h1 : (M : ℝ) ≤ N := by exact_mod_cast hN
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [ins _ x this, zero_mul, zero_mul]
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 lim) ε hε
  refine ⟨N1 + n + m, fun N hN => ?_⟩
  have hNe : N = (N - n) + n := by omega
  have b := hN1 (N - n) (by omega)
  rw [← hNe, dist_zero_right] at b
  have E := en_cut cg sg' N
  have full : ∫ x, (cu N x : ℂ) * conj (Ph g x) * g x = ∫ x, conj (Ph g x) * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : g x = 0
    · rw [hx, mul_zero, mul_zero]
    · have h1 : ‖x‖ ≤ (m : ℝ) + 1 := by
        by_contra hc; exact hx (image_eq_zero_of_notMem_tsupport (hm x (not_le.1 hc)))
      have h2 : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
      rw [cu_one N (by linarith), Complex.ofReal_one, one_mul]
  rw [full] at E
  have j1 : Integrable fun x => cu N x * ∑ α, ‖pd (Ph g) α x‖ ^ 2 :=
    ((cu_c1 N).continuous.mul (continuous_finsetSum _ fun α _ => (pd_cont cP α).norm.pow 2)).integrable_of_hasCompactSupport (cu_supp N).mul_right
  have low : ∫ x in closedBall (0 : E3) ((N : ℝ) + 1), ∑ α, ‖pd (Ph g) α x‖ ^ 2 ≤ ∫ x, cu N x * ∑ α, ‖pd (Ph g) α x‖ ^ 2 := by
    have : ∫ x in closedBall (0 : E3) ((N : ℝ) + 1), ∑ α, ‖pd (Ph g) α x‖ ^ 2 = ∫ x in closedBall (0 : E3) ((N : ℝ) + 1), cu N x * ∑ α, ‖pd (Ph g) α x‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => by
        simp only; rw [cu_one N (mem_closedBall_zero_iff.1 hx), one_mul]
    rw [this]
    exact setIntegral_le_integral j1 (Eventually.of_forall fun x => mul_nonneg (cu_le N x).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have re := congrArg Complex.re E
  rw [Complex.add_re, Complex.ofReal_re] at re
  have re2 : (4 * (Real.pi : ℂ) * ∫ x, conj (Ph g x) * g x).re = 4 * Real.pi * (∫ x, conj (Ph g x) * g x).re := by
    rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [re2] at re
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans b.le)).1
  linarith
end

end HR

#print axioms HR.en_le
