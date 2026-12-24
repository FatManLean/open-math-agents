import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- coordinate directions -/
noncomputable abbrev e (α : Fin 3) : E3 := EuclideanSpace.single α 1

/-! ### Mollification -/

lemma jensen {X : Type*} [MeasurableSpace X] {μ : Measure X} {k h : X → ℝ} (k0 : ∀ t, 0 ≤ k t)
    (k1 : ∫ t, k t ∂μ = 1) (ik : Integrable k μ) (i1 : Integrable (fun t => k t * h t) μ)
    (i2 : Integrable (fun t => k t * h t ^ 2) μ) : (∫ t, k t * h t ∂μ) ^ 2 ≤ ∫ t, k t * h t ^ 2 ∂μ := by
  set a := ∫ t, k t * h t ∂μ with ha
  have h0 : 0 ≤ ∫ t, k t * (h t - a) ^ 2 ∂μ := integral_nonneg fun t => mul_nonneg (k0 t) (sq_nonneg _)
  have h1 : ∫ t, k t * (h t - a) ^ 2 ∂μ = (∫ t, k t * h t ^ 2 ∂μ) - 2 * a * a + a ^ 2 := by
    have : ∀ t, k t * (h t - a) ^ 2 = k t * h t ^ 2 - 2 * a * (k t * h t) + a ^ 2 * k t := fun t => by ring
    simp only [this]
    have j : Integrable (fun t => k t * h t ^ 2 - 2 * a * (k t * h t)) μ := i2.sub (i1.const_mul _)
    rw [integral_add j (ik.const_mul _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const_mul, k1, ← ha]
    ring
  nlinarith

noncomputable def mo (η : ContDiffBump (0 : E3)) (f : E3 → ℂ) : E3 → ℂ :=
  MeasureTheory.convolution (η.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mo_eq (η : ContDiffBump (0 : E3)) (f : E3 → ℂ) (x : E3) :
    mo η f x = ∫ t, η.normed volume t • f (x - t) := rfl

lemma mo_eq' (η : ContDiffBump (0 : E3)) (f : E3 → ℂ) (x : E3) :
    mo η f x = ∫ y, η.normed volume (x - y) • f y := convolution_eq_swap _

lemma mo_c1 (η : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : LocallyIntegrable f) : ContDiff ℝ 1 (mo η f) :=
  η.hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (η.contDiff_normed) hf

lemma sq_int {f : E3 → ℂ} (hf : MemLp f 2) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf

lemma mo_sq (η : ContDiffBump (0 : E3)) {f : E3 → ℂ} (hf : MemLp f 2) :
    MemLp (mo η f) 2 ∧ ∫ x, ‖mo η f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
  have i2 := sq_int hf
  set k := η.normed (volume : Measure E3) with hk
  have k0 : ∀ t, 0 ≤ k t := η.nonneg_normed
  have ik : Integrable k := η.integrable_normed
  have ck : Continuous k := η.continuous_normed
  have k1 : ∫ t, k t = 1 := η.integral_normed
  obtain ⟨C, hC⟩ := (η.hasCompactSupport_normed (μ := (volume : Measure E3))).exists_bound_of_continuous ck
  set G : E3 → ℝ := MeasureTheory.convolution k (fun x => ‖f x‖ ^ 2) (ContinuousLinearMap.lsmul ℝ ℝ) volume with hG
  have iG : Integrable G := ik.integrable_convolution _ i2
  have eG : ∫ x, G x = ∫ x, ‖f x‖ ^ 2 := by
    rw [hG, integral_convolution _ ik i2, k1]; simp
  have hle : ∀ x, ‖mo η f x‖ ^ 2 ≤ G x := by
    intro x
    have j2 : Integrable fun t => k t * ‖f (x - t)‖ ^ 2 := by
      refine (i2.comp_sub_left x).bdd_mul (c := C) ck.aestronglyMeasurable (Eventually.of_forall hC)
    have m1 : AEStronglyMeasurable (fun t => ‖f (x - t)‖) volume :=
      (hf.1.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).norm
    have j1 : Integrable fun t => k t * ‖f (x - t)‖ := by
      refine (ik.add j2).mono (ck.aestronglyMeasurable.mul m1) (Eventually.of_forall fun t => ?_)
      have h0 := k0 t
      have hn := norm_nonneg (f (x - t))
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg h0 (sq_nonneg (‖f (x - t)‖ - 1)), mul_nonneg h0 (sq_nonneg (‖f (x - t)‖ + 1)), mul_nonneg h0 hn]
    have h1 : ‖mo η f x‖ ≤ ∫ t, k t * ‖f (x - t)‖ := by
      rw [mo_eq]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (k0 t)]
    calc ‖mo η f x‖ ^ 2 ≤ (∫ t, k t * ‖f (x - t)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ∫ t, k t * ‖f (x - t)‖ ^ 2 := jensen k0 k1 ik j1 j2
      _ = G x := rfl
  have cm : Continuous (mo η f) := (mo_c1 η (hf.locallyIntegrable one_le_two)).continuous
  have iF : Integrable fun x => ‖mo η f x‖ ^ 2 := by
    refine iG.mono (cm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hle x).trans (le_abs_self _)
  refine ⟨(memLp_two_iff_integrable_sq_norm cm.aestronglyMeasurable).2 iF, ?_⟩
  rw [← eG]
  exact integral_mono iF iG hle

/-- partial derivatives -/
noncomputable abbrev pd (F : E3 → ℂ) (α : Fin 3) (x : E3) : ℂ := fderiv ℝ F x (e α)

lemma mo_deriv (η : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (α : Fin 3) (x : E3) :
    pd (mo η f) α x = mo η (g α) x := by
  set k := η.normed (volume : Measure E3) with hk
  have ck : ContDiff ℝ 1 k := η.contDiff_normed
  have hc : HasCompactSupport k := η.hasCompactSupport_normed
  have hloc := h.1.locallyIntegrable one_le_two
  have hd := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) ck hloc x
  have hd' : fderiv ℝ (mo η f) x = _ := hd.fderiv
  -- the test function
  set ψ : E3 → ℂ := fun y => ((k (x - y) : ℝ) : ℂ) with hψ
  have cψ : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.comp (ck.comp (contDiff_const.sub contDiff_id))
  have sψ : HasCompactSupport ψ := by
    have : HasCompactSupport fun y => k (x - y) := hc.comp_homeomorph (Homeomorph.subLeft x)
    exact this.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have dψ : ∀ y, fderiv ℝ ψ y (e α) = -((fderiv ℝ k (x - y) (e α) : ℝ) : ℂ) := by
    intro y
    have h1 : HasFDerivAt (fun y => x - y) (-(ContinuousLinearMap.id ℝ E3)) y := (hasFDerivAt_id y).const_sub x
    have h2 := ((ck.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y h1
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp y h2
    have h4 : fderiv ℝ ψ y = _ := h3.fderiv
    rw [h4]
    simp
  have key := h.2.2 ψ cψ sψ α
  have e1 : ∫ y, f y * fderiv ℝ ψ y (e α) = -∫ y, fderiv ℝ k (x - y) (e α) • f y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [dψ y, Complex.real_smul]; ring
  have e2 : ∫ y, g α y * ψ y = mo η (g α) x := by
    rw [mo_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hψ]
    rw [Complex.real_smul]; ring
  rw [← e2]
  have e3 : pd (mo η f) α x = ∫ y, fderiv ℝ k (x - y) (e α) • f y := by
    unfold pd
    rw [hd', convolution_eq_swap]
    have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3 (fderiv ℝ k (x - t))) (f t)) volume := by
      have := (hc.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL E3)
        (ck.continuous_fderiv one_ne_zero) hloc x
      exact this.integrable_swap
    rw [ContinuousLinearMap.integral_apply hint]
    rfl
  rw [e3]
  have e4 : ∫ y, f y * fderiv ℝ ψ y (e α) = -∫ y, g α y * ψ y := key
  rw [e1] at e4
  exact neg_injective e4

/-- smooth approximation, almost everywhere, with control of the norms -/
theorem approx {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) :
    ∃ F : ℕ → E3 → ℂ, (∀ n, ContDiff ℝ 1 (F n)) ∧ (∀ n, MemLp (F n) 2) ∧ (∀ n α, MemLp (pd (F n) α) 2) ∧
      (∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧ (∀ n, ∫ x, ‖F n x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2) ∧
      ∀ n α, ∫ x, ‖pd (F n) α x‖ ^ 2 ≤ ∫ x, ‖g α x‖ ^ 2 := by
  let η : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith⟩
  have hd : ∀ n α, pd (mo (η n) f) α = mo (η n) (g α) := fun n α => funext fun x => mo_deriv (η n) h α x
  have hloc := h.1.locallyIntegrable one_le_two
  refine ⟨fun n => mo (η n) f, fun n => mo_c1 _ hloc, fun n => (mo_sq _ h.1).1, fun n α => ?_, ?_,
    fun n => (mo_sq _ h.1).2, fun n α => ?_⟩
  · rw [hd]; exact (mo_sq _ (h.2.1 α)).1
  · refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := η) (K := 2) ?_ ?_ hloc
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => ?_
      show 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
      exact le_rfl
  · rw [hd]; exact (mo_sq _ (h.2.1 α)).2
end HE
#print axioms HE.approx
