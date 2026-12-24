import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1
import Mathlib

/-!
# Strict binding gives a Hartree-Fock minimiser (step H1 of `hartree-fock-binds-a-negative-atomic-ion.R1`)

Credit: @FatManLean

Let `N = M + 1`, `Z = M ≥ 1`, and suppose some `N`-electron family has energy at most `a`, every `M`-electron
family has energy at least `b`, and `a < b`. Then the `N`-electron minimum is attained.

* `approx`, `hardy`, `coulomb`, `transl`: mollification of `H¹` functions, Hardy's inequality with any center,
  the resulting bound on `∫ |f|² / |x - a|`, and the translation estimate.
* `compactness`: a bounded sequence in `H¹` has a subsequence that converges weakly, almost everywhere, and in the
  nuclear attraction.
* `limit_family`: the limit of a minimising sequence, rotated so that its Gram matrix is diagonal, is an orthogonal
  family with norms at most one and with energy at most the infimum.
* `rounding`: the energy is affine in each occupation number, because the self-interaction cancels. So the occupation
  numbers can be rounded to `0` or `1` without raising the energy.
* `spread`, `fill`, `with_hole`: an empty orbital can be filled at an arbitrarily small cost, so a family with an empty
  orbital has energy at least `b`. By strict binding no orbital is empty, and the rounded family is a minimiser.
-/

section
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
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- total squared norm of the weak gradient -/
noncomputable def kin (g : Fin 3 → E3 → ℂ) : ℝ := ∑ α, ∫ x, ‖g α x‖ ^ 2
lemma kin_nonneg (g : Fin 3 → E3 → ℂ) : 0 ≤ kin g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma sum_sq_e3 (x : E3) : ∑ α, x α ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### Hardy's inequality -/

noncomputable def den (κ : ℝ) (a x : E3) : ℝ := ‖x - a‖ ^ 2 + κ ^ 2
noncomputable def vf (κ : ℝ) (a : E3) (α : Fin 3) (x : E3) : ℝ := (x α - a α) / den κ a x

lemma den_pos {κ : ℝ} (hκ : 0 < κ) (a x : E3) : 0 < den κ a x := by unfold den; positivity

lemma vf_deriv {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) :
    HasFDerivAt (vf κ a α) ((den κ a x)⁻¹ • (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) -
      ((x α - a α) / den κ a x ^ 2) • ((2 : ℝ) • innerSL ℝ (x - a))) x := by
  have hd := den_pos hκ a x
  have h1 : HasFDerivAt (fun x : E3 => x α - a α) (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj α : E3 →L[ℝ] ℝ).hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (den κ a) ((2 : ℝ) • innerSL ℝ (x - a)) x := by
    have h3 : HasFDerivAt (fun x : E3 => x - a) (ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).sub_const a
    have h4 := (h3.norm_sq).add_const (κ ^ 2)
    refine h4.congr_fderiv ?_
    ext v
    simp
  have h5 := h1.mul ((hasFDerivAt_inv hd.ne').comp x h2)
  have h6 : vf κ a α = fun x => (x α - a α) * (den κ a x)⁻¹ := by
    funext x; unfold vf; rw [div_eq_mul_inv]
  rw [h6]
  refine HasFDerivAt.congr_fderiv h5 ?_
  ext v
  simp
  field_simp
  ring

lemma vf_div {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) :
    fderiv ℝ (vf κ a α) x (e α) = (den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2 := by
  rw [(vf_deriv hκ a α x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_single_right]
  simp
  ring

lemma vf_bd {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) : (x α - a α) ^ 2 ≤ den κ a x := by
  have h := sum_sq_e3 (x - a)
  have h1 : (x α - a α) ^ 2 ≤ ∑ β, (x - a) β ^ 2 :=
    Finset.single_le_sum (f := fun β => (x - a) β ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ α)
  rw [h] at h1
  unfold den
  nlinarith [sq_nonneg κ]

lemma den_cont (κ : ℝ) (a : E3) : Continuous (den κ a) := by unfold den; fun_prop

lemma hardy_c1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h0 : MemLp F 2) (h1 : ∀ α, MemLp (pd F α) 2)
    {κ : ℝ} (hκ : 0 < κ) (a : E3) :
    Integrable (fun x => ‖F x‖ ^ 2 / den κ a x) ∧ ∫ x, ‖F x‖ ^ 2 / den κ a x ≤ 4 * kin (pd F) := by
  have dc := den_cont κ a
  have dp := den_pos hκ a
  have i0 := sq_int h0
  have id1 : ∀ α, Integrable fun x => ‖pd F α x‖ ^ 2 := fun α => sq_int (h1 α)
  have cp : ContDiff ℝ 1 (fun x => ‖F x‖ ^ 2) := c.norm_sq ℝ
  have cpd : ∀ α, Continuous (pd F α) := fun α => (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dle : ∀ x, κ ^ 2 ≤ den κ a x := fun x => by unfold den; nlinarith [sq_nonneg ‖x - a‖]
  have ipd : Integrable (fun x => ‖F x‖ ^ 2 / den κ a x) := by
    refine (i0.const_mul (κ ^ 2)⁻¹).mono (c.continuous.norm.pow 2 |>.div dc fun x => (dp x).ne').aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have := dp x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (dle x)) (by positivity)
  have dF : ∀ α x, fderiv ℝ (fun x => ‖F x‖ ^ 2) x (e α) = 2 * inner ℝ (F x) (pd F α x) := by
    intro α x
    have := (((c.differentiable one_ne_zero) x).hasFDerivAt.norm_sq).fderiv
    rw [this]
    show (2 • ((innerSL ℝ) (F x) ∘SL fderiv ℝ F x)) (e α) = _
    rw [two_smul, two_mul]
    rfl
  have cvf : ∀ α, Continuous (vf κ a α) := fun α => by
    unfold vf; exact Continuous.div (by fun_prop) dc fun x => (dp x).ne'
  have i1 : ∀ α, Integrable fun x => fderiv ℝ (fun x => ‖F x‖ ^ 2) x (e α) * vf κ a α x := by
      intro α
      simp only [dF]
      refine ((ipd.add (id1 α)).const_mul 1).mono ?_ (Eventually.of_forall fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        exact (continuous_const.mul (c.continuous.inner (cpd α))).mul (cvf α)
      · have hd := dp x
        have hin : |inner ℝ (F x) (pd F α x)| ≤ ‖F x‖ * ‖pd F α x‖ := abs_real_inner_le_norm _ _
        simp only [Pi.add_apply, one_mul]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _) (by positivity), abs_mul, abs_mul, abs_two]
        have hv : |vf κ a α x| ≤ (√(den κ a x))⁻¹ := by
          unfold vf
          rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
          have hs : 0 < √(den κ a x) := Real.sqrt_pos.2 hd
          have : (√(den κ a x))⁻¹ * den κ a x = √(den κ a x) := by
            rw [inv_mul_eq_div, Real.div_sqrt]
          rw [this]
          exact Real.abs_le_sqrt (vf_bd hκ a α x)
        have hs : 0 < √(den κ a x) := Real.sqrt_pos.2 hd
        have e2 : ‖F x‖ ^ 2 / den κ a x = (‖F x‖ * (√(den κ a x))⁻¹) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, div_eq_mul_inv]
        rw [e2]
        calc 2 * |inner ℝ (F x) (pd F α x)| * |vf κ a α x| ≤ 2 * (‖F x‖ * ‖pd F α x‖) * (√(den κ a x))⁻¹ := by
              gcongr
          _ ≤ (‖F x‖ * (√(den κ a x))⁻¹) ^ 2 + ‖pd F α x‖ ^ 2 := by
              nlinarith [sq_nonneg (‖F x‖ * (√(den κ a x))⁻¹ - ‖pd F α x‖)]
  have ibp : ∀ α, ∫ x, ‖F x‖ ^ 2 * ((den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2) =
      -∫ x, 2 * inner ℝ (F x) (pd F α x) * vf κ a α x := by
    intro α
    have i2 : Integrable fun x => ‖F x‖ ^ 2 * fderiv ℝ (vf κ a α) x (e α) := by
      simp only [vf_div hκ]
      refine (ipd.const_mul 3).mono ?_ (Eventually.of_forall fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine (c.continuous.norm.pow 2).mul (((dc.inv₀ fun x => (dp x).ne')).sub ?_)
        exact Continuous.div (by fun_prop) (dc.pow 2) fun x => (pow_pos (dp x) 2).ne'
      · have hd := dp x
        have hb := vf_bd hκ a α x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F x‖ ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 3 * (‖F x‖ ^ 2 / den κ a x))]
        have h3 : |(den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2| ≤ 3 * (den κ a x)⁻¹ := by
          have h4 : 2 * (x α - a α) ^ 2 / den κ a x ^ 2 ≤ 2 * (den κ a x)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have : 2 * (den κ a x)⁻¹ * den κ a x ^ 2 = 2 * den κ a x := by field_simp
            rw [this]; linarith
          have h5 : 0 ≤ 2 * (x α - a α) ^ 2 / den κ a x ^ 2 := by positivity
          have h6 : 0 < (den κ a x)⁻¹ := by positivity
          rw [abs_le]; constructor <;> linarith
        calc ‖F x‖ ^ 2 * |(den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2| ≤ ‖F x‖ ^ 2 * (3 * (den κ a x)⁻¹) := by
              gcongr
          _ = 3 * (‖F x‖ ^ 2 / den κ a x) := by rw [div_eq_mul_inv]; ring
    have i3 : Integrable fun x => ‖F x‖ ^ 2 * vf κ a α x := by
      refine ((ipd.add i0).const_mul 1).mono ((c.continuous.norm.pow 2).mul (cvf α)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hd := dp x
      simp only [Pi.add_apply, one_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _) (by positivity), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖F x‖ ^ 2)]
      have hv : |vf κ a α x| ≤ (den κ a x)⁻¹ + 1 := by
        unfold vf
        rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
        have h1 : ((den κ a x)⁻¹ + 1) * den κ a x = 1 + den κ a x := by field_simp
        rw [h1]
        have := vf_bd hκ a α x
        nlinarith [sq_abs (x α - a α), sq_nonneg (|x α - a α| - 1), abs_nonneg (x α - a α)]
      calc ‖F x‖ ^ 2 * |vf κ a α x| ≤ ‖F x‖ ^ 2 * ((den κ a x)⁻¹ + 1) := by gcongr
        _ = ‖F x‖ ^ 2 / den κ a x + ‖F x‖ ^ 2 := by rw [div_eq_mul_inv]; ring
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 α) i2 i3
      (fun x _ => (cp.differentiable one_ne_zero) x) (fun x _ => (vf_deriv hκ a α x).differentiableAt)
    simp only [vf_div hκ, dF] at this
    exact this
  refine ⟨ipd, ?_⟩
  have iq : ∀ α, Integrable fun x => ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2) := by
    intro α
    refine ipd.mono ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ((c.continuous.norm.pow 2).mul ?_)
      exact Continuous.div (by fun_prop) (dc.pow 2) fun x => (pow_pos (dp x) 2).ne'
    · have hd := dp x
      have hb := vf_bd hκ a α x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_mul_inv (‖F x‖ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (den κ a x)⁻¹ * den κ a x ^ 2 = den κ a x := by field_simp
      rw [this]; exact hb
  have bd : ∀ α, (∫ x, ‖F x‖ ^ 2 / den κ a x) - 2 * (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) ≤
      (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) / 2 + 2 * ∫ x, ‖pd F α x‖ ^ 2 := by
    intro α
    have e1 : (∫ x, ‖F x‖ ^ 2 / den κ a x) - 2 * (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) =
        ∫ x, ‖F x‖ ^ 2 * ((den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2) := by
      rw [← integral_const_mul, ← integral_sub ipd ((iq α).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have i1' := i1 α
    simp only [dF] at i1'
    rw [e1, ibp α, ← integral_neg, ← integral_div, ← integral_const_mul,
      ← integral_add ((iq α).div_const 2) ((id1 α).const_mul 2)]
    refine integral_mono i1'.neg (((iq α).div_const 2).add ((id1 α).const_mul 2)) fun x => ?_
    have hin : |inner ℝ (F x) (pd F α x)| ≤ ‖F x‖ * ‖pd F α x‖ := abs_real_inner_le_norm _ _
    have e2 : (x α - a α) ^ 2 / den κ a x ^ 2 = |vf κ a α x| ^ 2 := by unfold vf; rw [sq_abs, div_pow]
    simp only
    rw [e2]
    have h1 : -(2 * inner ℝ (F x) (pd F α x) * vf κ a α x) ≤ 2 * (‖F x‖ * ‖pd F α x‖) * |vf κ a α x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    refine h1.trans ?_
    nlinarith [sq_nonneg (‖F x‖ * |vf κ a α x| - 2 * ‖pd F α x‖)]
  have sq : ∑ α, ∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2) ≤ ∫ x, ‖F x‖ ^ 2 / den κ a x := by
    rw [← integral_finsetSum _ fun α _ => iq α]
    refine integral_mono (integrable_finsetSum _ fun α _ => iq α) ipd fun x => ?_
    have hd := dp x
    have h := sum_sq_e3 (x - a)
    simp only
    rw [← Finset.mul_sum, ← Finset.sum_div, div_eq_mul_inv (‖F x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h' : ∑ α, (x α - a α) ^ 2 = ‖x - a‖ ^ 2 := by rw [← h]; rfl
    rw [h', div_le_iff₀ (by positivity)]
    have : (den κ a x)⁻¹ * den κ a x ^ 2 = den κ a x := by field_simp
    rw [this]; unfold den; nlinarith [sq_nonneg κ]
  have b0 := bd 0
  have b1 := bd 1
  have b2 := bd 2
  have k0 : kin (pd F) = (∫ x, ‖pd F 0 x‖ ^ 2) + (∫ x, ‖pd F 1 x‖ ^ 2) + ∫ x, ‖pd F 2 x‖ ^ 2 := by
    unfold kin; rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at sq
  rw [k0]
  linarith

/-- Hardy's inequality for `H¹`, with any center -/
theorem hardy {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) ∧ ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 ≤ 4 * kin g := by
  obtain ⟨F, c, m0, m1, ae, n0, n1⟩ := approx h
  have kn : ∀ n, kin (pd (F n)) ≤ kin g := fun n => Finset.sum_le_sum fun α _ => n1 n α
  have hk := kin_nonneg g
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ : ∀ n, 0 < κ n := fun n => by show 0 < 1 / ((n : ℝ) + 1); positivity
  have tκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ne : ∀ᵐ x : E3, x ≠ a := by simp [ae_iff]
  have lim : ∀ᵐ x : E3, Tendsto (fun n => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop
      (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2))) := by
    filter_upwards [ae, ne] with x hx hxa
    refine ENNReal.tendsto_ofReal ?_
    have hr : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    refine Tendsto.div (hx.norm.pow 2) ?_ (by positivity)
    unfold den
    simpa using (tκ.pow 2).const_add (‖x - a‖ ^ 2)
  have meas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) volume := fun n =>
    ((hardy_c1 (c n) (m0 n) (m1 n) (hκ n) a).1.1.aemeasurable).ennreal_ofReal
  have bound : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) ≤ ENNReal.ofReal (4 * kin g) := by
    calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [lim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop := lintegral_liminf_le' meas
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (4 * kin g)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          have hh := hardy_c1 (c n) (m0 n) (m1 n) (hκ n) a
          rw [← ofReal_integral_eq_lintegral_ofReal hh.1 (Eventually.of_forall fun x => by
            have := den_pos (hκ n) a x
            simp only [Pi.zero_apply]; positivity)]
          exact ENNReal.ofReal_le_ofReal (hh.2.trans (by linarith [kn n]))
      _ = ENNReal.ofReal (4 * kin g) := by simp
  have mf : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) volume := by
    have h1 : AEMeasurable (fun x => ‖f x‖ ^ 2) volume := (h.1.1.norm.aemeasurable).pow_const 2
    exact (h1.div (by fun_prop : Measurable fun x : E3 => ‖x - a‖ ^ 2).aemeasurable).aestronglyMeasurable
  have nn : 0 ≤ᵐ[volume] fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 := Eventually.of_forall fun x => by
    simp only [Pi.zero_apply]; positivity
  refine ⟨⟨mf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal nn]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn mf]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) bound

/-- the Coulomb inequality `∫ |f|²/|x-a| ≤ 2 ‖f‖ ‖∇f‖`, in a form with a free parameter -/
theorem coulomb {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
      ∀ t : ℝ, 0 < t → ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ≤ t * (4 * kin g) + (∫ x, ‖f x‖ ^ 2) / (4 * t) := by
  obtain ⟨i2, b2⟩ := hardy h a
  have i0 := sq_int h.1
  have pt : ∀ t : ℝ, 0 < t → ∀ x : E3, ‖f x‖ ^ 2 / ‖x - a‖ ≤ t * (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + ‖f x‖ ^ 2 / (4 * t) := by
    intro t ht x
    by_cases hx : ‖x - a‖ = 0
    · rw [hx]; simp; positivity
    · have hr : 0 < ‖x - a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      have : ‖x - a‖⁻¹ ≤ t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹ := by
        have h1 : t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹ - ‖x - a‖⁻¹ = (2 * t * ‖x - a‖⁻¹ - 1) ^ 2 * (4 * t)⁻¹ := by
          field_simp; ring
        have h2 : 0 ≤ (2 * t * ‖x - a‖⁻¹ - 1) ^ 2 * (4 * t)⁻¹ := by positivity
        linarith
      calc ‖f x‖ ^ 2 / ‖x - a‖ = ‖f x‖ ^ 2 * ‖x - a‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖f x‖ ^ 2 * (t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have mf : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) volume := by
    have h1 : AEMeasurable (fun x => ‖f x‖ ^ 2) volume := (h.1.1.norm.aemeasurable).pow_const 2
    exact (h1.div (by fun_prop : Measurable fun x : E3 => ‖x - a‖).aemeasurable).aestronglyMeasurable
  have i1 : Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) := by
    refine ((i2.const_mul 1).add (i0.div_const (4 * 1))).mono mf (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (pt 1 one_pos x).trans (le_abs_self _)
  refine ⟨i1, fun t ht => ?_⟩
  refine (integral_mono i1 ((i2.const_mul t).add (i0.div_const (4 * t))) (pt t ht)).trans ?_
  have : ∫ x, (t * (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + ‖f x‖ ^ 2 / (4 * t)) =
      t * (∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) / (4 * t) := by
    rw [integral_add (i2.const_mul t) (i0.div_const _), integral_const_mul, integral_div]
  refine le_trans (le_of_eq this) ?_
  have := mul_le_mul_of_nonneg_left b2 ht.le
  linarith
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

lemma e3_sum (t : E3) : t = ∑ α, t α • e α := by
  ext i
  simp [Fin.sum_univ_three, e]
  fin_cases i <;> simp

lemma fderiv_bd {F : E3 → ℂ} (y t : E3) : ‖fderiv ℝ F y t‖ ^ 2 ≤ ‖t‖ ^ 2 * ∑ α, ‖pd F α y‖ ^ 2 := by
  have h1 : fderiv ℝ F y t = ∑ α, (t α : ℝ) • pd F α y := by
    conv_lhs => rw [e3_sum t]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul]
  have h2 : ‖fderiv ℝ F y t‖ ≤ ∑ α, |t α| * ‖pd F α y‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : (∑ α, |t α| * ‖pd F α y‖) ^ 2 ≤ (∑ α, |t α| ^ 2) * ∑ α, ‖pd F α y‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ α, |t α| ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs]
  rw [h4] at h3
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

lemma transl_c1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h1 : ∀ α, MemLp (pd F α) 2) (t : E3) :
    ∫⁻ x, ENNReal.ofReal (‖F (x + t) - F x‖ ^ 2) ≤ ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2) := by
  have cd : Continuous (fderiv ℝ F) := c.continuous_fderiv one_ne_zero
  have cpd : ∀ α, Continuous (pd F α) := fun α => cd.clm_apply continuous_const
  set G : E3 → ℝ := fun y => ‖t‖ ^ 2 * ∑ α, ‖pd F α y‖ ^ 2 with hG
  have cG : Continuous G := by
    refine continuous_const.mul (continuous_finsetSum _ fun α _ => (cpd α).norm.pow 2)
  have G0 : ∀ y, 0 ≤ G y := fun y => by simp only [hG]; positivity
  have id1 : ∀ α, Integrable fun x => ‖pd F α x‖ ^ 2 := fun α => sq_int (h1 α)
  have iG : Integrable G := (integrable_finsetSum _ fun α _ => id1 α).const_mul _
  have eG : ∫ y, G y = ‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2 := by
    simp only [hG]
    rw [integral_const_mul, integral_finsetSum _ fun α _ => id1 α]
  have pt : ∀ x, ‖F (x + t) - F x‖ ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, G (x + s • t) := by
    intro x
    have cl : Continuous fun s : ℝ => fderiv ℝ F (x + s • t) t := (cd.comp (by fun_prop)).clm_apply continuous_const
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (x + s • t)) (fderiv ℝ F (x + s • t) t) s := by
      intro s _
      have h2 : HasDerivAt (fun s : ℝ => x + s • t) t s := by
        simpa using ((hasDerivAt_id s).smul_const t).const_add x
      exact ((c.differentiable one_ne_zero) (x + s • t)).hasFDerivAt.comp_hasDerivAt s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (cl.intervalIntegrable _ _)
    rw [one_smul, zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one] at h3
    have fin : ∀ {H : ℝ → ℝ}, Continuous H → IntegrableOn H (Ioc 0 1) := fun hH =>
      hH.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have j := jensen (μ := volume.restrict (Ioc (0 : ℝ) 1)) (k := fun _ => 1) (h := fun s => ‖fderiv ℝ F (x + s • t) t‖)
      (fun _ => zero_le_one) (by simp) (fin continuous_const) (by simp only [one_mul]; exact fin cl.norm)
      (by simp only [one_mul]; exact fin (cl.norm.pow 2))
    simp only [one_mul] at j
    rw [← h3]
    calc ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ F (x + s • t) t‖ ^ 2
        ≤ (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ F (x + s • t) t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ F (x + s • t) t‖ ^ 2 := j
      _ ≤ _ := setIntegral_mono (fin (cl.norm.pow 2)) (fin (cG.comp (by fun_prop))) fun s => fderiv_bd _ _
  calc ∫⁻ x, ENNReal.ofReal (‖F (x + t) - F x‖ ^ 2)
      ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G (x + s • t)) := by
        refine lintegral_mono fun x => ?_
        have ig : IntegrableOn (fun s : ℝ => G (x + s • t)) (Ioc 0 1) :=
          (cG.comp (by fun_prop : Continuous fun s : ℝ => x + s • t)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall fun s => G0 _)]
        exact ENNReal.ofReal_le_ofReal (pt x)
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (G (x + s • t)) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.measurable_ofReal.comp (cG.comp (by fun_prop : Continuous fun p : E3 × ℝ => p.1 + p.2 • t)).measurable).aemeasurable
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ y, G y) := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_add_right_eq_self (fun y => ENNReal.ofReal (G y)) (s • t),
          ← ofReal_integral_eq_lintegral_ofReal iG (Eventually.of_forall G0)]
    _ = ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2) := by
        rw [eG]; simp

/-- `H¹` functions move little in `L²` under small translations -/
theorem transl {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (t : E3) :
    ∫⁻ x, ENNReal.ofReal (‖f (x + t) - f x‖ ^ 2) ≤ ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2) := by
  obtain ⟨F, c, m0, m1, ae, n0, n1⟩ := approx h
  have ae' : ∀ᵐ x : E3, Tendsto (fun n => F n (x + t)) atTop (𝓝 (f (x + t))) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae ae
  calc ∫⁻ x, ENNReal.ofReal (‖f (x + t) - f x‖ ^ 2)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖F n (x + t) - F n x‖ ^ 2)) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae, ae'] with x hx hx'
        exact ((ENNReal.tendsto_ofReal ((hx'.sub hx).norm.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖F n (x + t) - F n x‖ ^ 2)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have := (c n).continuous
        exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x => ‖F n (x + t) - F n x‖ ^ 2).measurable
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        refine (transl_c1 (c n) (m1 n) t).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => n1 n α) (by positivity)
    _ = _ := by simp
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-! ### Weak sequential compactness in `L²` -/

/-- weak convergence in `L²`, tested against conjugates -/
def Wk (u : ℕ → E3 → ℂ) (v : E3 → ℂ) : Prop :=
  ∀ q : E3 → ℂ, MemLp q 2 → Tendsto (fun n => ∫ x, conj (q x) * u n x) atTop (𝓝 (∫ x, conj (q x) * v x))

lemma Wk.sub {u : ℕ → E3 → ℂ} {v : E3 → ℂ} (h : Wk u v) {k : ℕ → ℕ} (hk : StrictMono k) : Wk (fun n => u (k n)) v :=
  fun q hq => (h q hq).comp hk.tendsto_atTop

lemma mul_int {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) : Integrable fun x => conj (f x) * g x := by
  have := hf.star.integrable_mul hg
  exact this

lemma weak1 (u : ℕ → E3 → ℂ) (h : ∀ n, MemLp (u n) 2) (C : ℝ) (hC : ∀ n, ∫ x, ‖u n x‖ ^ 2 ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v, MemLp v 2 ∧ Wk (fun n => u (k n)) v := by
  let U : ℕ → Lp ℂ 2 (volume : Measure E3) := fun n => (h n).toLp (u n)
  have hU : ∀ n, ‖U n‖ ≤ √C := by
    intro n
    have h1 : ‖U n‖ ^ 2 = ∫ x, ‖u n x‖ ^ 2 := by
      have h2 : ((‖U n‖ ^ 2 : ℝ) : ℂ) = inner ℂ (U n) (U n) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h3 : inner ℂ (U n) (U n) = ((∫ x, ‖u n x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [(h n).coeFn_toLp] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      exact_mod_cast h2.trans h3
    rw [← Real.sqrt_sq (norm_nonneg (U n)), h1]
    exact Real.sqrt_le_sqrt (hC n)
  let Φ : ℕ → WeakDual ℂ (Lp ℂ 2 (volume : Measure E3)) := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure E3)) (U n))
  have hΦ : ∀ n, Φ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual ℂ (Lp ℂ 2 (volume : Measure E3))) (√C) := by
    intro n
    have : ‖InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure E3)) (U n)‖ ≤ √C := by
      rw [LinearIsometryEquiv.norm_map]; exact hU n
    simpa [Φ, mem_closedBall_zero_iff] using this
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 (volume : Measure E3)) := inferInstance
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure E3)) := inferInstance
  obtain ⟨a, _, k, hk, ht⟩ := WeakDual.isSeqCompact_closedBall ℂ (Lp ℂ 2 (volume : Measure E3)) 0 (√C) hΦ
  let v0 : Lp ℂ 2 (volume : Measure E3) := (InnerProductSpace.toDual ℂ _).symm (WeakDual.toStrongDual a)
  refine ⟨k, hk, v0, Lp.memLp v0, fun q hq => ?_⟩
  have h1 := (tendsto_iff_forall_eval_tendsto_topDualPairing.1 ht) (hq.toLp q)
  have e1 : ∀ n, topDualPairing ℂ (Lp ℂ 2 (volume : Measure E3)) (Φ (k n)) (hq.toLp q) =
      ∫ x, conj (u (k n) x) * q x := by
    intro n
    have : topDualPairing ℂ (Lp ℂ 2 (volume : Measure E3)) (Φ (k n)) (hq.toLp q) = inner ℂ (U (k n)) (hq.toLp q) := rfl
    rw [this, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h (k n)).coeFn_toLp, hq.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, mul_comm]
  have e2 : topDualPairing ℂ (Lp ℂ 2 (volume : Measure E3)) a (hq.toLp q) = ∫ x, conj (v0 x) * q x := by
    have : topDualPairing ℂ (Lp ℂ 2 (volume : Measure E3)) a (hq.toLp q) = inner ℂ v0 (hq.toLp q) := by
      show WeakDual.toStrongDual a (hq.toLp q) = _
      exact InnerProductSpace.toDual_symm_apply.symm
    rw [this, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq.coeFn_toLp] with x hx'
    rw [hx', RCLike.inner_apply, mul_comm]
  have h2 : Tendsto (fun n => ∫ x, conj (u (k n) x) * q x) atTop (𝓝 (∫ x, conj (v0 x) * q x)) := by
    rw [← e2]
    refine Tendsto.congr e1 ?_
    exact h1
  have conjI : ∀ w : E3 → ℂ, ∫ x, conj (q x) * w x = conj (∫ x, conj (w x) * q x) := by
    intro w
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj]; ring
  simp only [conjI]
  exact (Complex.continuous_conj.tendsto _).comp h2

lemma weakFam {ι : Type*} (s : Finset ι) (u : ι → ℕ → E3 → ℂ) (h : ∀ i n, MemLp (u i n) 2) (C : ℝ)
    (hC : ∀ i n, ∫ x, ‖u i n x‖ ^ 2 ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ s, ∃ v, MemLp v 2 ∧ Wk (fun n => u i (k n)) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k, hk, hs⟩ := ih
    obtain ⟨l, hl, v, hv, hw⟩ := weak1 (fun n => u a (k n)) (fun n => h a _) C fun n => hC a _
    refine ⟨k ∘ l, hk.comp hl, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨v, hv, hw⟩
    · obtain ⟨v', hv', hw'⟩ := hs i hi
      exact ⟨v', hv', hw'.sub hl⟩

lemma weak_grad {u : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ} (h : ∀ n, IsH1 (u n) (g n)) {v : E3 → ℂ}
    {w : Fin 3 → E3 → ℂ} (hv : MemLp v 2) (hw : ∀ α, MemLp (w α) 2) (h1 : Wk u v) (h2 : ∀ α, Wk (fun n => g n α) (w α)) :
    IsH1 v w := by
  refine ⟨hv, hw, fun ψ hψ hc α => ?_⟩
  have cd : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α 1)) rfl
  have m1 : MemLp (fun x => conj (fderiv ℝ ψ x (EuclideanSpace.single α 1))) 2 :=
    (Complex.continuous_conj.comp cd).memLp_of_hasCompactSupport (sd.comp_left (g := conj) (map_zero _))
  have m2 : MemLp (fun x => conj (ψ x)) 2 :=
    (Complex.continuous_conj.comp hψ.continuous).memLp_of_hasCompactSupport (hc.comp_left (g := conj) (map_zero _))
  have t1 := h1 _ m1
  have t2 := (h2 α _ m2).neg
  simp only [Complex.conj_conj] at t1 t2
  have e1 : ∀ n, ∫ x, fderiv ℝ ψ x (EuclideanSpace.single α 1) * u n x = -∫ x, ψ x * g n α x := by
    intro n
    have := (h n).2.2 ψ hψ hc α
    simp only [mul_comm (u n _), mul_comm (g n α _)] at this
    exact this
  simp only [e1] at t1
  have := tendsto_nhds_unique t1 t2
  simp only [mul_comm (v _), mul_comm (w α _)]
  exact this

/-! ### Strong local convergence -/

lemma h1_sub {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (h' : IsH1 f' g') :
    IsH1 (fun x => f x - f' x) (fun α x => g α x - g' α x) := by
  refine ⟨h.1.sub h'.1, fun α => (h.2.1 α).sub (h'.2.1 α), fun ψ hψ hc α => ?_⟩
  have cd : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α 1)) rfl
  have m1 : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) 2 := cd.memLp_of_hasCompactSupport sd
  have m2 : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport hc
  have a1 := h.2.2 ψ hψ hc α
  have a2 := h'.2.2 ψ hψ hc α
  simp only [sub_mul]
  have j1 : Integrable (fun x => f x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := h.1.integrable_mul m1
  have j2 : Integrable (fun x => f' x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := h'.1.integrable_mul m1
  have j3 : Integrable (fun x => g α x * ψ x) := (h.2.1 α).integrable_mul m2
  have j4 : Integrable (fun x => g' α x * ψ x) := (h'.2.1 α).integrable_mul m2
  rw [integral_sub j1 j2, integral_sub j3 j4, a1, a2]
  ring

lemma sq_sub_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- mollification at scale `rOut` moves an `H¹` function by at most `rOut ‖∇f‖` -/
lemma mo_close (η : ContDiffBump (0 : E3)) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) :
    ∫ x, ‖f x - mo η f x‖ ^ 2 ≤ η.rOut ^ 2 * kin g := by
  set k := η.normed (volume : Measure E3) with hk
  have k0 : ∀ t, 0 ≤ k t := η.nonneg_normed
  have ik : Integrable k := η.integrable_normed
  have ck : Continuous k := η.continuous_normed
  have k1 : ∫ t, k t = 1 := η.integral_normed
  obtain ⟨C, hC⟩ := (η.hasCompactSupport_normed (μ := (volume : Measure E3))).exists_bound_of_continuous ck
  have m0 : MemLp (fun x => f x - mo η f x) 2 := h.1.sub (mo_sq η h.1).1
  have hK := kin_nonneg g
  have pt : ∀ x, ENNReal.ofReal (‖f x - mo η f x‖ ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (k t) * ENNReal.ofReal (‖f (x - t) - f x‖ ^ 2) := by
    intro x
    have mt : MemLp (fun t => f (x - t)) 2 := h.1.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have b1 : Integrable fun t => k t * ‖f (x - t)‖ ^ 2 :=
      (sq_int mt).bdd_mul (c := C) ck.aestronglyMeasurable (Eventually.of_forall hC)
    have i2 : Integrable fun t => k t * ‖f (x - t) - f x‖ ^ 2 := by
      refine ((b1.const_mul 2).add (ik.const_mul (2 * ‖f x‖ ^ 2))).mono
        (ck.aestronglyMeasurable.mul ((mt.1.sub aestronglyMeasurable_const).norm.pow 2)) (Eventually.of_forall fun t => ?_)
      have h0 := k0 t
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (sq_sub_le (f (x - t)) (f x)) h0]
    have i1 : Integrable fun t => k t * ‖f (x - t) - f x‖ := by
      refine (ik.add i2).mono (ck.aestronglyMeasurable.mul (mt.1.sub aestronglyMeasurable_const).norm) (Eventually.of_forall fun t => ?_)
      have h0 := k0 t
      have hn := norm_nonneg (f (x - t) - f x)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg h0 (sq_nonneg (‖f (x - t) - f x‖ - 1)), mul_nonneg h0 hn]
    have ismul : Integrable fun t => k t • (f (x - t) - f x) := by
      refine i1.mono (ck.aestronglyMeasurable.smul (mt.1.sub aestronglyMeasurable_const)) (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm]
    have e1 : mo η f x - f x = ∫ t, k t • (f (x - t) - f x) := by
      have i3 : Integrable fun t => k t • f x := ik.smul_const _
      have i4 : Integrable fun t => k t • f (x - t) := by
        refine (ismul.add i3).congr (Eventually.of_forall fun t => ?_)
        simp only [Pi.add_apply, smul_sub, sub_add_cancel]
      simp only [smul_sub]
      rw [integral_sub i4 i3, integral_smul_const, k1, one_smul]
      rfl
    have h1 : ‖f x - mo η f x‖ ≤ ∫ t, k t * ‖f (x - t) - f x‖ := by
      rw [norm_sub_rev, e1]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (k0 t)]
    have h2 : ‖f x - mo η f x‖ ^ 2 ≤ ∫ t, k t * ‖f (x - t) - f x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (jensen k0 k1 ik i1 i2)
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun t => mul_nonneg (k0 t) (sq_nonneg _))]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (k0 t)]
  have mjoint : AEMeasurable (Function.uncurry fun (x t : E3) => ENNReal.ofReal (k t) * ENNReal.ofReal (‖f (x - t) - f x‖ ^ 2))
      ((volume : Measure E3).prod volume) := by
    have m1 : AEStronglyMeasurable (fun p : E3 × E3 => f (p.1 - p.2)) ((volume : Measure E3).prod volume) :=
      h.1.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have m2 : AEStronglyMeasurable (fun p : E3 × E3 => f p.1) ((volume : Measure E3).prod volume) := h.1.1.comp_fst
    have m3 : AEMeasurable (fun p : E3 × E3 => ENNReal.ofReal (k p.2)) ((volume : Measure E3).prod volume) :=
      (ENNReal.measurable_ofReal.comp (ck.measurable.comp measurable_snd)).aemeasurable
    exact m3.mul ((m1.sub m2).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have sup : ∀ t, k t ≠ 0 → ‖t‖ ≤ η.rOut := by
    intro t ht
    have : t ∈ Function.support k := ht
    rw [hk, η.support_normed_eq] at this
    simpa using (mem_ball_zero_iff.1 this).le
  have tot : ∫⁻ x, ENNReal.ofReal (‖f x - mo η f x‖ ^ 2) ≤ ENNReal.ofReal (η.rOut ^ 2 * kin g) := by
    calc ∫⁻ x, ENNReal.ofReal (‖f x - mo η f x‖ ^ 2)
        ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (k t) * ENNReal.ofReal (‖f (x - t) - f x‖ ^ 2) := lintegral_mono pt
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (k t) * ENNReal.ofReal (‖f (x - t) - f x‖ ^ 2) := lintegral_lintegral_swap mjoint
      _ ≤ ∫⁻ t, ENNReal.ofReal (k t) * ENNReal.ofReal (η.rOut ^ 2 * kin g) := by
          refine lintegral_mono fun t => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          by_cases ht : k t = 0
          · simp [ht]
          · refine mul_le_mul_right ?_ _
            have := transl h (-t)
            simp only [← sub_eq_add_neg, norm_neg] at this
            refine this.trans (ENNReal.ofReal_le_ofReal ?_)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (sup t ht) 2) hK
      _ = ENNReal.ofReal (η.rOut ^ 2 * kin g) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal ik (Eventually.of_forall k0), k1]
          simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity) (sq_int m0).1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) tot

/-- weak convergence to zero with bounded gradients gives local strong convergence -/
lemma local_strong {w : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ} (h : ∀ n, IsH1 (w n) (g n)) {D : ℝ}
    (h0 : ∀ n, ∫ x, ‖w n x‖ ^ 2 ≤ D) (h1 : ∀ n, kin (g n) ≤ D) (hw : Wk w fun _ => 0) (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ‖w n x‖ ^ 2) atTop (𝓝 0) := by
  have D0 : 0 ≤ D := (kin_nonneg _).trans (h1 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * (ρ ^ 2 * D) < ε / 2 := by
    refine ⟨min 1 (ε / (8 * (D + 1))), by positivity, ?_⟩
    have a1 : min 1 (ε / (8 * (D + 1))) ≤ 1 := min_le_left _ _
    have a2 : min 1 (ε / (8 * (D + 1))) ≤ ε / (8 * (D + 1)) := min_le_right _ _
    have a0 : 0 < min 1 (ε / (8 * (D + 1))) := by positivity
    have a3 : min 1 (ε / (8 * (D + 1))) ^ 2 ≤ ε / (8 * (D + 1)) := by nlinarith
    have a4 : ε / (8 * (D + 1)) * D ≤ ε / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right a3 D0]
  let η : ContDiffBump (0 : E3) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set k := η.normed (volume : Measure E3) with hk
  have k0 : ∀ t, 0 ≤ k t := η.nonneg_normed
  have ik : Integrable k := η.integrable_normed
  have ck : Continuous k := η.continuous_normed
  have k1 : ∫ t, k t = 1 := η.integral_normed
  have sk : HasCompactSupport k := η.hasCompactSupport_normed
  obtain ⟨C, hC⟩ := sk.exists_bound_of_continuous ck
  have mk : MemLp k 2 := ck.memLp_of_hasCompactSupport sk
  -- pointwise convergence of the mollified sequence
  have p1 : ∀ x, Tendsto (fun n => mo η (w n) x) atTop (𝓝 0) := by
    intro x
    have mq : MemLp (fun y => ((k (x - y) : ℝ) : ℂ)) 2 :=
      MemLp.ofReal (K := ℂ) (mk.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    have := hw _ mq
    simp only [Complex.conj_ofReal, mul_zero, integral_zero] at this
    refine this.congr fun n => ?_
    rw [mo_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Complex.real_smul]
  -- uniform bound
  have p2 : ∀ n x, ‖mo η (w n) x‖ ^ 2 ≤ (∫ y, k y ^ 2) * D := by
    intro n x
    have mq : MemLp (fun y => k (x - y)) 2 := mk.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have a1 : ‖mo η (w n) x‖ ≤ ∫ y, |k (x - y)| * ‖w n y‖ := by
      rw [mo_eq']
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [norm_smul, Real.norm_eq_abs]
    have a2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E3)) Real.HolderConjugate.two_two
      (f := fun y => |k (x - y)|) (g := fun y => ‖w n y‖) (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using mq.norm) (by simpa using (h n).1.norm)
    have e1 : ∫ y, |k (x - y)| ^ (2 : ℝ) = ∫ y, k y ^ 2 := by
      have : ∀ y, |k (x - y)| ^ (2 : ℝ) = k (x - y) ^ 2 := fun y => by
        rw [Real.rpow_two, sq_abs]
      simp only [this]
      exact integral_sub_left_eq_self (fun y => k y ^ 2) volume x
    have e2 : ∫ y, ‖w n y‖ ^ (2 : ℝ) = ∫ y, ‖w n y‖ ^ 2 := by simp only [Real.rpow_two]
    rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at a2
    have a3 := a1.trans a2
    have n1 : 0 ≤ ∫ y, k y ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have n2 : 0 ≤ ∫ y, ‖w n y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc ‖mo η (w n) x‖ ^ 2 ≤ (√(∫ y, k y ^ 2) * √(∫ y, ‖w n y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a3 2
      _ = (∫ y, k y ^ 2) * ∫ y, ‖w n y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt n1, Real.sq_sqrt n2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h0 n) n1
  have cm : ∀ n, Continuous (mo η (w n)) := fun n => (mo_c1 η ((h n).1.locallyIntegrable one_le_two)).continuous
  have p3 : Tendsto (fun n => ∫ x in Metric.closedBall (0 : E3) R, ‖mo η (w n) x‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Metric.closedBall (0 : E3) R))
      (F := fun n x => ‖mo η (w n) x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (∫ y, k y ^ 2) * D)
      (fun n => ((cm n).norm.pow 2).aestronglyMeasurable)
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact p2 n x)
      (Eventually.of_forall fun x => by simpa using (p1 x).norm.pow 2)
    simpa using this
  rw [Metric.tendsto_atTop] at p3
  obtain ⟨N, hN⟩ := p3 (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have q1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at q1 ⊢
  have m1 := (mo_sq η (h n).1).1
  have m2 : MemLp (fun x => w n x - mo η (w n) x) 2 := (h n).1.sub m1
  have q2 := mo_close η (h n)
  have q3 : ∫ x in Metric.closedBall (0 : E3) R, ‖w n x - mo η (w n) x‖ ^ 2 ≤ ρ ^ 2 * D := by
    refine (setIntegral_le_integral (sq_int m2) (Eventually.of_forall fun _ => by simp only [Pi.zero_apply]; positivity)).trans ?_
    refine q2.trans ?_
    show ρ ^ 2 * kin (g n) ≤ _
    exact mul_le_mul_of_nonneg_left (h1 n) (by positivity)
  have q4 : ∫ x in Metric.closedBall (0 : E3) R, ‖w n x‖ ^ 2 ≤
      2 * (∫ x in Metric.closedBall (0 : E3) R, ‖w n x - mo η (w n) x‖ ^ 2) +
        2 * ∫ x in Metric.closedBall (0 : E3) R, ‖mo η (w n) x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int m2).integrableOn.const_mul 2) ((sq_int m1).integrableOn.const_mul 2)]
    refine integral_mono (sq_int (h n).1).integrableOn (((sq_int m2).integrableOn.const_mul 2).add ((sq_int m1).integrableOn.const_mul 2)) fun x => ?_
    have h3 := norm_add_le (w n x - mo η (w n) x) (mo η (w n) x)
    rw [sub_add_cancel] at h3
    simp only
    nlinarith [sq_nonneg (‖w n x - mo η (w n) x‖ - ‖mo η (w n) x‖), norm_nonneg (w n x), norm_nonneg (w n x - mo η (w n) x), norm_nonneg (mo η (w n) x)]
  linarith
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

lemma kin_sub_le {g g' : Fin 3 → E3 → ℂ} (h : ∀ α, MemLp (g α) 2) (h' : ∀ α, MemLp (g' α) 2) :
    kin (fun α x => g α x - g' α x) ≤ 2 * kin g + 2 * kin g' := by
  unfold kin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int (h α)).const_mul 2) ((sq_int (h' α)).const_mul 2)]
  exact integral_mono (sq_int ((h α).sub (h' α))) (((sq_int (h α)).const_mul 2).add ((sq_int (h' α)).const_mul 2))
    fun x => sq_sub_le _ _

lemma sq_sub_int {f f' : E3 → ℂ} (h : MemLp f 2) (h' : MemLp f' 2) :
    ∫ x, ‖f x - f' x‖ ^ 2 ≤ 2 * (∫ x, ‖f x‖ ^ 2) + 2 * ∫ x, ‖f' x‖ ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int h).const_mul 2) ((sq_int h').const_mul 2)]
  exact integral_mono (sq_int (h.sub h')) (((sq_int h).const_mul 2).add ((sq_int h').const_mul 2)) fun x => sq_sub_le _ _

/-- the nuclear attraction is weakly continuous -/
lemma nuclear_zero {w : ℕ → E3 → ℂ} {g : ℕ → Fin 3 → E3 → ℂ} (h : ∀ n, IsH1 (w n) (g n)) {D : ℝ}
    (h0 : ∀ n, ∫ x, ‖w n x‖ ^ 2 ≤ D) (h1 : ∀ n, kin (g n) ≤ D) (hw : Wk w fun _ => 0) :
    Tendsto (fun n => ∫ x, ‖w n x‖ ^ 2 / ‖x‖) atTop (𝓝 0) := by
  have D0 : 0 ≤ D := (kin_nonneg _).trans (h1 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (16 * (D + 1)) with hδ
  set R : ℝ := 4 * (D + 1) / ε with hR
  have δ0 : 0 < δ := by positivity
  have R0 : 0 < R := by positivity
  have t := (local_strong h h0 h1 hw R).const_mul δ⁻¹
  rw [mul_zero, Metric.tendsto_atTop] at t
  obtain ⟨N, hN⟩ := t (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have q := hN n hn
  have nn : 0 ≤ ∫ x in Metric.closedBall (0 : E3) R, ‖w n x‖ ^ 2 := integral_nonneg fun _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at q
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  have i0 := sq_int (h n).1
  obtain ⟨i2, b2⟩ := hardy (h n) 0
  have i1 := (coulomb (h n) 0).1
  simp only [sub_zero] at i2 b2 i1
  have iR : Integrable ((Metric.closedBall (0 : E3) R).indicator fun x => ‖w n x‖ ^ 2) :=
    i0.indicator Metric.isClosed_closedBall.measurableSet
  have pt : ∀ x, ‖w n x‖ ^ 2 / ‖x‖ ≤ δ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) +
      δ⁻¹ * (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x + R⁻¹ * ‖w n x‖ ^ 2 := by
    intro x
    have a0 : 0 ≤ ‖w n x‖ ^ 2 := by positivity
    have a1 : 0 ≤ δ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) := by positivity
    have a2 : 0 ≤ (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x :=
      indicator_nonneg (fun _ _ => by positivity) _
    have a3 : 0 ≤ δ⁻¹ * (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x := by positivity
    have a4 : 0 ≤ R⁻¹ * ‖w n x‖ ^ 2 := by positivity
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, div_zero]; rw [hx0] at a1; linarith
    have hx : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    by_cases c1 : ‖x‖ ≤ δ
    · have : ‖w n x‖ ^ 2 / ‖x‖ ≤ δ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) := by
        have e : ‖w n x‖ ^ 2 / ‖x‖ = ‖x‖ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) := by field_simp
        rw [e]; exact mul_le_mul_of_nonneg_right c1 (by positivity)
      linarith
    · by_cases c2 : ‖x‖ ≤ R
      · have m : x ∈ Metric.closedBall (0 : E3) R := by simpa using c2
        have : ‖w n x‖ ^ 2 / ‖x‖ ≤ δ⁻¹ * (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x := by
          rw [indicator_of_mem m, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ δ0 (not_le.1 c1).le) a0
        linarith
      · have : ‖w n x‖ ^ 2 / ‖x‖ ≤ R⁻¹ * ‖w n x‖ ^ 2 := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ R0 (not_le.1 c2).le) a0
        linarith
  have j1 := i2.const_mul δ
  have j2 := iR.const_mul δ⁻¹
  have j3 := i0.const_mul R⁻¹
  have j12 : Integrable fun x => δ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) +
      δ⁻¹ * (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x := j1.add j2
  have tot := integral_mono i1 (j12.add j3) pt
  have e : ∫ x, (δ * (‖w n x‖ ^ 2 / ‖x‖ ^ 2) +
      δ⁻¹ * (Metric.closedBall (0 : E3) R).indicator (fun x => ‖w n x‖ ^ 2) x + R⁻¹ * ‖w n x‖ ^ 2) =
      δ * (∫ x, ‖w n x‖ ^ 2 / ‖x‖ ^ 2) + δ⁻¹ * (∫ x in Metric.closedBall (0 : E3) R, ‖w n x‖ ^ 2) + R⁻¹ * ∫ x, ‖w n x‖ ^ 2 := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator Metric.isClosed_closedBall.measurableSet]
  have tot' := tot.trans (le_of_eq e)
  have c1 : δ * (∫ x, ‖w n x‖ ^ 2 / ‖x‖ ^ 2) ≤ ε / 4 := by
    have : δ * (∫ x, ‖w n x‖ ^ 2 / ‖x‖ ^ 2) ≤ δ * (4 * D) := mul_le_mul_of_nonneg_left (b2.trans (by linarith [h1 n])) δ0.le
    have e3 : δ * (4 * (D + 1)) = ε / 4 := by rw [hδ]; field_simp; norm_num
    nlinarith
  have c3 : R⁻¹ * (∫ x, ‖w n x‖ ^ 2) ≤ ε / 4 := by
    have : R⁻¹ * (∫ x, ‖w n x‖ ^ 2) ≤ R⁻¹ * D := mul_le_mul_of_nonneg_left (h0 n) (by positivity)
    have e3 : R⁻¹ * (D + 1) = ε / 4 := by rw [hR]; field_simp
    have : 0 < R⁻¹ := by positivity
    nlinarith
  linarith

lemma wk_diff {u : ℕ → E3 → ℂ} {v : E3 → ℂ} (hu : ∀ n, MemLp (u n) 2) (hv : MemLp v 2) (h : Wk u v) :
    Wk (fun n x => u n x - v x) fun _ => 0 := by
  intro q hq
  have := (h q hq).sub_const (∫ x, conj (q x) * v x)
  rw [sub_self] at this
  simp only [mul_zero, integral_zero]
  refine this.congr fun n => ?_
  rw [← integral_sub (mul_int hq (hu n)) (mul_int hq hv)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

/-- lower semicontinuity of a squared norm, in the form used below -/
lemma sq_lower {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    2 * (∫ x, conj (a x) * b x).re - ∫ x, ‖a x‖ ^ 2 ≤ ∫ x, ‖b x‖ ^ 2 := by
  have e : ∫ x, ‖b x - a x‖ ^ 2 = (∫ x, ‖b x‖ ^ 2) - 2 * (∫ x, conj (a x) * b x).re + ∫ x, ‖a x‖ ^ 2 := by
    have i1 := mul_int ha hb
    have i2 : Integrable fun x => (conj (a x) * b x).re := i1.re
    have e1 : (∫ x, conj (a x) * b x).re = ∫ x, (conj (a x) * b x).re := (integral_re i1).symm
    have j : Integrable fun x => ‖b x‖ ^ 2 - 2 * (conj (a x) * b x).re := (sq_int hb).sub (i2.const_mul 2)
    rw [e1, ← integral_const_mul, ← integral_sub (sq_int hb) (i2.const_mul 2), ← integral_add j (sq_int ha)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have : 0 ≤ ∫ x, ‖b x - a x‖ ^ 2 := integral_nonneg fun _ => by positivity
  linarith

/-- compactness for a finite family of bounded `H¹` sequences -/
theorem compactness {ι : Type*} [Fintype ι] (u : ι → ℕ → E3 → ℂ) (g : ι → ℕ → Fin 3 → E3 → ℂ)
    (h : ∀ i n, IsH1 (u i n) (g i n)) (C : ℝ) (h0 : ∀ i n, ∫ x, ‖u i n x‖ ^ 2 ≤ C) (h1 : ∀ i n, kin (g i n) ≤ C) :
    ∃ (k : ℕ → ℕ) (v : ι → E3 → ℂ) (w : ι → Fin 3 → E3 → ℂ), StrictMono k ∧ (∀ i, IsH1 (v i) (w i)) ∧
      (∀ i, Wk (fun n => u i (k n)) (v i)) ∧ (∀ i α, Wk (fun n => g i (k n) α) (w i α)) ∧
      (∀ i, ∀ᵐ x, Tendsto (fun n => u i (k n) x) atTop (𝓝 (v i x))) ∧
      ∀ i, Tendsto (fun n => ∫ x, ‖u i (k n) x‖ ^ 2 / ‖x‖) atTop (𝓝 (∫ x, ‖v i x‖ ^ 2 / ‖x‖)) := by
  classical
  have g0 : ∀ i n α, ∫ x, ‖g i n α x‖ ^ 2 ≤ C := fun i n α =>
    (Finset.single_le_sum (f := fun α => ∫ x, ‖g i n α x‖ ^ 2) (fun _ _ => integral_nonneg fun _ => by positivity)
      (Finset.mem_univ α)).trans (h1 i n)
  obtain ⟨k, hk, H⟩ := weakFam (Finset.univ : Finset (ι × Option (Fin 3)))
    (fun p n => match p.2 with | none => u p.1 n | some α => g p.1 n α)
    (fun p n => by rcases p with ⟨i, _ | α⟩; exacts [(h i n).1, (h i n).2.1 α]) C
    (fun p n => by rcases p with ⟨i, _ | α⟩; exacts [h0 i n, g0 i n α])
  choose! V hV using H
  let v : ι → E3 → ℂ := fun i => V (i, none)
  let w : ι → Fin 3 → E3 → ℂ := fun i α => V (i, some α)
  have hv : ∀ i, MemLp (v i) 2 := fun i => (hV (i, none) (Finset.mem_univ _)).1
  have hw : ∀ i α, MemLp (w i α) 2 := fun i α => (hV (i, some α) (Finset.mem_univ _)).1
  have wv : ∀ i, Wk (fun n => u i (k n)) (v i) := fun i => (hV (i, none) (Finset.mem_univ _)).2
  have ww : ∀ i α, Wk (fun n => g i (k n) α) (w i α) := fun i α => (hV (i, some α) (Finset.mem_univ _)).2
  have hH : ∀ i, IsH1 (v i) (w i) := fun i => weak_grad (fun n => h i (k n)) (hv i) (hw i) (wv i) (ww i)
  have hd : ∀ i n, IsH1 (fun x => u i (k n) x - v i x) (fun α x => g i (k n) α x - w i α x) := fun i n =>
    h1_sub (h i (k n)) (hH i)
  have z : ∀ i, Tendsto (fun n => ∫ x, ‖u i (k n) x - v i x‖ ^ 2 / ‖x‖) atTop (𝓝 0) := by
    intro i
    refine nuclear_zero (D := 2 * C + 2 * ((∫ x, ‖v i x‖ ^ 2) + kin (w i))) (hd i) (fun n => ?_) (fun n => ?_)
      (wk_diff (fun n => (h i (k n)).1) (hv i) (wv i))
    · refine (sq_sub_int (h i (k n)).1 (hv i)).trans ?_
      have := h0 i (k n)
      have := kin_nonneg (w i)
      linarith
    · refine (kin_sub_le (h i (k n)).2.1 (hw i)).trans ?_
      have := h1 i (k n)
      have : 0 ≤ ∫ x, ‖v i x‖ ^ 2 := integral_nonneg fun _ => by positivity
      linarith
  -- almost everywhere convergence along a further subsequence
  let H : ℕ → E3 → ℝ := fun n x => ∑ i, ‖u i (k n) x - v i x‖ ^ 2 / ‖x‖
  have iH : ∀ i n, Integrable fun x => ‖u i (k n) x - v i x‖ ^ 2 / ‖x‖ := fun i n => by
    simpa only [sub_zero] using (coulomb (hd i n) 0).1
  have iS : ∀ n, Integrable (H n) := fun n => integrable_finsetSum _ fun i _ => iH i n
  have H0 : ∀ n x, 0 ≤ H n x := fun n x => Finset.sum_nonneg fun _ _ => by positivity
  have tH : Tendsto (fun n => ∫ x, H n x) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => z i
    simp only [Finset.sum_const_zero] at this
    refine this.congr fun n => ?_
    rw [integral_finsetSum _ fun i _ => iH i n]
  have mH : TendstoInMeasure volume H atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (iS n).1) aestronglyMeasurable_const ?_
    have e : ∀ n, eLpNorm (H n - fun _ => (0 : ℝ)) 1 volume = ENNReal.ofReal (∫ x, H n x) := by
      intro n
      have : (H n - fun _ => (0 : ℝ)) = H n := by funext x; simp
      rw [this, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (iS n) (Eventually.of_forall (H0 n))]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (H0 n x)]
    simp only [e]
    simpa using ENNReal.tendsto_ofReal tH
  obtain ⟨l, hl, hae⟩ := mH.exists_seq_tendsto_ae
  refine ⟨k ∘ l, v, w, hk.comp hl, hH, fun i => (wv i).sub hl, fun i α => (ww i α).sub hl, fun i => ?_, fun i => ?_⟩
  · have ne : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hae, ne] with x hx hx0
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have a1 : Tendsto (fun n => ‖u i (k (l n)) x - v i x‖ ^ 2 / ‖x‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => by positivity) (fun n => Finset.single_le_sum
        (f := fun i => ‖u i (k (l n)) x - v i x‖ ^ 2 / ‖x‖) (fun _ _ => by positivity) (Finset.mem_univ i)) hx
    have a2 : Tendsto (fun n => ‖u i (k (l n)) x - v i x‖ ^ 2) atTop (𝓝 0) := by
      have := a1.mul_const ‖x‖
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      field_simp
    have a3 : Tendsto (fun n => ‖u i (k (l n)) x - v i x‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp a2
      rw [Real.sqrt_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp]
      rw [Real.sqrt_sq (norm_nonneg _)]
    exact tendsto_iff_norm_sub_tendsto_zero.2 a3
  · -- nuclear attraction
    have hq : MemLp (fun x => v i x / (‖x‖ : ℂ)) 2 := by
      have m : AEStronglyMeasurable (fun x => v i x / (‖x‖ : ℂ)) volume :=
        ((hv i).1.aemeasurable.div (by fun_prop : Measurable fun x : E3 => (‖x‖ : ℂ)).aemeasurable).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm m).2 ?_
      have := (hardy (hH i) 0).1
      simp only [sub_zero] at this
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [norm_div, Complex.norm_real, norm_norm, div_pow]
    have t1 := ((wk_diff (fun n => (h i (k n)).1) (hv i) (wv i)) _ hq).comp hl.tendsto_atTop
    simp only [mul_zero, integral_zero] at t1
    have t2 := (((z i).comp hl.tendsto_atTop).add (((Complex.continuous_re.tendsto _).comp t1).const_mul 2)).add_const
      (∫ x, ‖v i x‖ ^ 2 / ‖x‖)
    simp only [Complex.zero_re, mul_zero, zero_add] at t2
    refine t2.congr fun n => ?_
    simp only [Function.comp]
    have i1 := mul_int hq (hd i (l n)).1
    have i2 : Integrable fun x => (conj (v i x / (‖x‖ : ℂ)) * (u i (k (l n)) x - v i x)).re := i1.re
    have i3 : Integrable fun x => ‖v i x‖ ^ 2 / ‖x‖ := by simpa only [sub_zero] using (coulomb (hH i) 0).1
    have e1 : (∫ x, conj (v i x / (‖x‖ : ℂ)) * (u i (k (l n)) x - v i x)).re =
        ∫ x, (conj (v i x / (‖x‖ : ℂ)) * (u i (k (l n)) x - v i x)).re := (integral_re i1).symm
    have j : Integrable fun x => ‖u i (k (l n)) x - v i x‖ ^ 2 / ‖x‖ +
      2 * (conj (v i x / (‖x‖ : ℂ)) * (u i (k (l n)) x - v i x)).re := (iH i (l n)).add (i2.const_mul 2)
    rw [e1, ← integral_const_mul, ← integral_add (iH i (l n)) (i2.const_mul 2), ← integral_add j i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    have e2 : (conj (v i x / (‖x‖ : ℂ)) * (u i (k (l n)) x - v i x)).re =
        (conj (v i x) * (u i (k (l n)) x - v i x)).re / ‖x‖ := by
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_re]
    rw [e2]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- all components of the family are in `H¹` -/
def Fam {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Prop :=
  ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)
noncomputable def TT {N : ℕ} (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : ℝ := ∑ i, ∑ σ, kin (g i σ)
noncomputable def AA {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : ℝ := ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖
noncomputable def WW {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (z : E3 × E3) : ℝ :=
  (density φ z.1 * density φ z.2 - ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2) / dist z.1 z.2
noncomputable def DD {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : ℝ :=
  ∫ z, WW φ z ∂((volume : Measure E3).prod volume)

lemma density_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) : 0 ≤ density φ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma dm_le {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x y : E3) :
    ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2 ≤ density φ x * density φ y := by
  have h : ∀ σ τ, ‖densityMatrix φ x σ y τ‖ ^ 2 ≤ (∑ i, ‖φ i x σ‖ ^ 2) * ∑ i, ‖φ i y τ‖ ^ 2 := by
    intro σ τ
    have h1 : ‖densityMatrix φ x σ y τ‖ ≤ ∑ i, ‖φ i x σ‖ * ‖φ i y τ‖ := by
      unfold densityMatrix
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, RCLike.norm_conj]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => h σ τ).trans (le_of_eq ?_)
  unfold density
  rw [Finset.sum_comm (f := fun i σ => ‖φ i x σ‖ ^ 2), Finset.sum_comm (f := fun i σ => ‖φ i y σ‖ ^ 2), Finset.sum_mul_sum]

lemma WW_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (z : E3 × E3) : 0 ≤ WW φ z :=
  div_nonneg (sub_nonneg.2 (dm_le φ _ _)) dist_nonneg

/-- the basic two-electron bound -/
lemma coul_pair {f h : E3 → ℂ} {gh : Fin 3 → E3 → ℂ} (hf : MemLp f 2) (hh : IsH1 h gh) :
    Integrable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) ∧
      ∀ t : ℝ, 0 < t → ∫ z : E3 × E3, ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤
        (∫ x, ‖f x‖ ^ 2) * (t * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * t)) := by
  have m : AEStronglyMeasurable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
    have m1 : AEMeasurable (fun z : E3 × E3 => ‖f z.1‖ ^ 2) ((volume : Measure E3).prod volume) :=
      (hf.1.comp_fst.norm.aemeasurable).pow_const 2
    have m2 : AEMeasurable (fun z : E3 × E3 => ‖h z.2‖ ^ 2) ((volume : Measure E3).prod volume) :=
      (hh.1.1.comp_snd.norm.aemeasurable).pow_const 2
    exact ((m1.mul m2).div (by fun_prop : Measurable fun z : E3 × E3 => dist z.1 z.2).aemeasurable).aestronglyMeasurable
  have e : ∀ x y : E3, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y = ‖f x‖ ^ 2 * (‖h y‖ ^ 2 / ‖y - x‖) := fun x y => by
    rw [dist_comm, dist_eq_norm, mul_div_assoc]
  have in1 : ∀ x : E3, Integrable fun y => ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := fun x => by
    simp only [e]; exact (coulomb hh x).1.const_mul _
  have in2 : ∀ t : ℝ, 0 < t → ∀ x : E3, ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y ≤
      ‖f x‖ ^ 2 * (t * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * t)) := fun t ht x => by
    simp only [e]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((coulomb hh x).2 t ht) (by positivity)
  have nn : ∀ x : E3, 0 ≤ ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := fun x => integral_nonneg fun _ => by positivity
  have i0 := sq_int hf
  have io : Integrable fun x => ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := by
    refine (i0.mul_const (1 * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * 1))).mono m.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (nn x)]
    exact (in2 1 one_pos x).trans (le_abs_self _)
  have I : Integrable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
    refine (integrable_prod_iff m).2 ⟨Eventually.of_forall fun x => in1 x, ?_⟩
    refine io.congr (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨I, fun t ht => ?_⟩
  rw [integral_prod _ I, ← integral_mul_const]
  exact integral_mono io (i0.mul_const _) (in2 t ht)

/-- `ρ(x) ρ'(y) / |x-y|` is integrable -/
lemma rho_int {N N' : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {φ' : Fin N' → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    {g' : Fin N' → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (h' : Fam φ' g') :
    Integrable (fun z : E3 × E3 => density φ z.1 * density φ' z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
  have e : (fun z : E3 × E3 => density φ z.1 * density φ' z.2 / dist z.1 z.2) = fun z => ∑ i, ∑ σ, ∑ j, ∑ τ,
      ‖φ i z.1 σ‖ ^ 2 * ‖φ' j z.2 τ‖ ^ 2 / dist z.1 z.2 := by
    funext z
    unfold density
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun τ _ => (coul_pair (h i σ).1 (h' j τ)).1

lemma WW_meas {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} (h : ∀ i σ, AEStronglyMeasurable (fun x => φ i x σ) volume) :
    AEStronglyMeasurable (WW φ) ((volume : Measure E3).prod volume) := by
  have a1 : ∀ i σ, AEStronglyMeasurable (fun z : E3 × E3 => φ i z.1 σ) ((volume : Measure E3).prod volume) := fun i σ => (h i σ).comp_fst
  have a2 : ∀ i σ, AEStronglyMeasurable (fun z : E3 × E3 => φ i z.2 σ) ((volume : Measure E3).prod volume) := fun i σ => (h i σ).comp_snd
  have b1 : AEMeasurable (fun z : E3 × E3 => density φ z.1) ((volume : Measure E3).prod volume) := by
    unfold density
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun σ _ => (a1 i σ).norm.aemeasurable.pow_const 2
  have b2 : AEMeasurable (fun z : E3 × E3 => density φ z.2) ((volume : Measure E3).prod volume) := by
    unfold density
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun σ _ => (a2 i σ).norm.aemeasurable.pow_const 2
  have b3 : AEMeasurable (fun z : E3 × E3 => ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2) ((volume : Measure E3).prod volume) := by
    refine Finset.aemeasurable_fun_sum _ fun σ _ => Finset.aemeasurable_fun_sum _ fun τ _ => ?_
    have : AEStronglyMeasurable (fun z : E3 × E3 => densityMatrix φ z.1 σ z.2 τ) ((volume : Measure E3).prod volume) := by
      unfold densityMatrix
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (a1 i σ).mul (Complex.continuous_conj.comp_aestronglyMeasurable (a2 i τ))
    exact this.norm.aemeasurable.pow_const 2
  exact (((b1.mul b2).sub b3).div (by fun_prop : Measurable fun z : E3 × E3 => dist z.1 z.2).aemeasurable).aestronglyMeasurable

lemma WW_int {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) :
    Integrable (WW φ) ((volume : Measure E3).prod volume) := by
  refine (rho_int h h).mono (WW_meas fun i σ => (h i σ).1.1) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (WW_nonneg φ z)]
  refine le_trans ?_ (le_abs_self _)
  unfold WW
  refine div_le_div_of_nonneg_right ?_ dist_nonneg
  have : 0 ≤ ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma nuc_int {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) : Integrable fun x => ‖f x‖ ^ 2 / ‖x‖ := by
  simpa only [sub_zero] using (coulomb h 0).1

theorem energy_eq {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ) :
    hfEnergy Z φ g = TT g / 2 - Z * AA φ + DD φ / 2 := by
  have e1 : ∀ i σ, ∫ x, ((∑ α, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2) =
      kin (g i σ) / 2 - Z * ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ := by
    intro i σ
    have i1 : Integrable fun x => (∑ α, ‖g i σ α x‖ ^ 2) / 2 :=
      (integrable_finsetSum _ fun α _ => sq_int ((h i σ).2.1 α)).div_const 2
    have i2 : Integrable fun x => Z * (‖φ i x σ‖ ^ 2 / ‖x‖) := (nuc_int (h i σ)).const_mul Z
    have e2 : ∀ x : E3, Z / ‖x‖ * ‖φ i x σ‖ ^ 2 = Z * (‖φ i x σ‖ ^ 2 / ‖x‖) := fun x => by ring
    simp only [e2]
    rw [integral_sub i1 i2, integral_const_mul, integral_div, integral_finsetSum _ fun α _ => sq_int ((h i σ).2.1 α)]
    rfl
  have e3 : ∫ x, (∫ y, (density φ x * density φ y - (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y) = DD φ :=
    (integral_prod _ (WW_int h)).symm
  unfold hfEnergy
  rw [e3]
  simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  unfold TT AA
  ring

lemma TT_nonneg {N : ℕ} (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : 0 ≤ TT g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => kin_nonneg _
lemma DD_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : 0 ≤ DD φ := integral_nonneg fun z => WW_nonneg φ z

/-! ### Rescaling the orbitals -/

noncomputable def scφ {N : ℕ} (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) : Fin N → E3 → Fin 2 → ℂ :=
  fun i x σ => (m i : ℂ) * φ i x σ
noncomputable def scg {N : ℕ} (m : Fin N → ℝ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
  fun i σ α x => (m i : ℂ) * g i σ α x

lemma h1_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (c : ℂ) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  refine ⟨h.1.const_mul c, fun α => (h.2.1 α).const_mul c, ?_⟩
  intro ψ hψ hc α
  have := h.2.2 ψ hψ hc α
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, this, mul_neg]

lemma sc_fam {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (m : Fin N → ℝ) :
    Fam (scφ m φ) (scg m g) := fun i σ => h1_smul (h i σ) _

lemma nsq (c : ℝ) (z : ℂ) : ‖(c : ℂ) * z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma TT_sc {N : ℕ} (m : Fin N → ℝ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) :
    TT (scg m g) = ∑ i, m i ^ 2 * ∑ σ, kin (g i σ) := by
  unfold TT
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold kin scg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [nsq]
  rw [integral_const_mul]

lemma AA_sc {N : ℕ} (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) :
    AA (scφ m φ) = ∑ i, m i ^ 2 * ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ := by
  unfold AA
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold scφ
  simp only [nsq, mul_div_assoc]
  rw [integral_const_mul]

/-- the interaction is affine in the square of each scaling factor, because the self-interaction cancels -/
lemma WW_affine {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (m m0 m1 : Fin N → ℝ) (k : Fin N) (s : ℝ)
    (hk : m k ^ 2 = s) (h0 : m0 k = 0) (h1 : m1 k = 1) (e0 : ∀ i, i ≠ k → m0 i = m i) (e1 : ∀ i, i ≠ k → m1 i = m i)
    (z : E3 × E3) : WW (scφ m φ) z = (1 - s) * WW (scφ m0 φ) z + s * WW (scφ m1 φ) z := by
  -- split off the orbital `k`
  set ρ : E3 → ℝ := fun x => ∑ i ∈ Finset.univ.erase k, m i ^ 2 * ∑ σ, ‖φ i x σ‖ ^ 2 with hρ
  set r : E3 → ℝ := fun x => ∑ σ, ‖φ k x σ‖ ^ 2 with hr
  set G : Fin 2 → Fin 2 → ℂ := fun σ τ => ∑ i ∈ Finset.univ.erase k, ((m i ^ 2 : ℝ) : ℂ) * (φ i z.1 σ * conj (φ i z.2 τ)) with hG
  set p : Fin 2 → Fin 2 → ℂ := fun σ τ => φ k z.1 σ * conj (φ k z.2 τ) with hp
  have dgen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → ∀ x, density (scφ n φ) x = ρ x + n k ^ 2 * r x := by
    intro n hn x
    unfold density scφ
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [nsq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn i (Finset.ne_of_mem_erase hi)]
  have ggen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → ∀ σ τ,
      densityMatrix (scφ n φ) z.1 σ z.2 τ = G σ τ + ((n k ^ 2 : ℝ) : ℂ) * p σ τ := by
    intro n hn σ τ
    unfold densityMatrix scφ
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hn i (Finset.ne_of_mem_erase hi), map_mul, Complex.conj_ofReal]
      push_cast; ring
    · rw [map_mul, Complex.conj_ofReal]
      push_cast; ring
  have expand : ∀ (c : ℝ) (a b : ℂ), ‖a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + c * (2 * (a * conj b).re) + c ^ 2 * ‖b‖ ^ 2 := by
    intro c a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have self : ∑ σ, ∑ τ, ‖p σ τ‖ ^ 2 = r z.1 * r z.2 := by
    simp only [hp, hr, norm_mul, RCLike.norm_conj, mul_pow, Finset.sum_mul_sum]
  have gen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → WW (scφ n φ) z =
      ((ρ z.1 * ρ z.2 - ∑ σ, ∑ τ, ‖G σ τ‖ ^ 2) + n k ^ 2 * (ρ z.1 * r z.2 + r z.1 * ρ z.2 -
        ∑ σ, ∑ τ, 2 * (G σ τ * conj (p σ τ)).re)) / dist z.1 z.2 := by
    intro n hn
    unfold WW
    rw [dgen n hn, dgen n hn]
    simp only [ggen n hn, expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [self]
    congr 1
    ring
  rw [gen m (fun _ _ => rfl), gen m0 e0, gen m1 e1, hk, h0, h1]
  ring

lemma energy_affine {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ)
    (m m0 m1 : Fin N → ℝ) (k : Fin N) (s : ℝ)
    (hk : m k ^ 2 = s) (h0 : m0 k = 0) (h1 : m1 k = 1) (e0 : ∀ i, i ≠ k → m0 i = m i) (e1 : ∀ i, i ≠ k → m1 i = m i) :
    hfEnergy Z (scφ m φ) (scg m g) = (1 - s) * hfEnergy Z (scφ m0 φ) (scg m0 g) + s * hfEnergy Z (scφ m1 φ) (scg m1 g) := by
  rw [energy_eq (sc_fam h m), energy_eq (sc_fam h m0), energy_eq (sc_fam h m1)]
  have hD : DD (scφ m φ) = (1 - s) * DD (scφ m0 φ) + s * DD (scφ m1 φ) := by
    unfold DD
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((WW_int (sc_fam h m0)).const_mul _) ((WW_int (sc_fam h m1)).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun z => WW_affine φ m m0 m1 k s hk h0 h1 e0 e1 z)
  have lin : ∀ q : Fin N → ℝ, ∑ i, m i ^ 2 * q i = (1 - s) * ∑ i, m0 i ^ 2 * q i + s * ∑ i, m1 i ^ 2 * q i := by
    intro q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · rw [hi, hk, h0, h1]; ring
    · rw [e0 i hi, e1 i hi]; ring
  rw [hD, TT_sc, TT_sc, TT_sc, AA_sc, AA_sc, AA_sc, lin, lin fun i => ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖]
  ring

/-- rounding occupation numbers in `[0,1]` to `0` or `1` without raising the energy -/
theorem rounding {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ)
    (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1) :
    ∃ t : Fin N → ℝ, (∀ i, t i = 0 ∨ t i = 1) ∧ hfEnergy Z (scφ t φ) (scg t g) ≤ hfEnergy Z (scφ m φ) (scg m g) := by
  classical
  have key : ∀ S : Finset (Fin N), ∃ t : Fin N → ℝ, (∀ i ∈ S, t i = 0 ∨ t i = 1) ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      hfEnergy Z (scφ t φ) (scg t g) ≤ hfEnergy Z (scφ m φ) (scg m g) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨m, by simp, hm, le_rfl⟩
    | insert k S _ ih =>
      obtain ⟨t, t1, t2, t3⟩ := ih
      set t0' := Function.update t k 0 with ht0
      set t1' := Function.update t k 1 with ht1
      have aff := energy_affine h Z t t0' t1' k (t k ^ 2) rfl (by simp [ht0]) (by simp [ht1])
        (fun i hi => by simp [ht0, hi]) (fun i hi => by simp [ht1, hi])
      have s0 : 0 ≤ t k ^ 2 := by positivity
      have s1 : t k ^ 2 ≤ 1 := pow_le_one₀ (t2 k).1 (t2 k).2
      have good : ∀ c : ℝ, c = 0 ∨ c = 1 → (∀ i ∈ insert k S, Function.update t k c i = 0 ∨ Function.update t k c i = 1) ∧
          ∀ i, 0 ≤ Function.update t k c i ∧ Function.update t k c i ≤ 1 := by
        intro c hc
        refine ⟨fun i hi => ?_, fun i => ?_⟩
        · by_cases hik : i = k
          · subst hik; simpa using hc
          · rw [Function.update_of_ne hik]
            exact t1 i ((Finset.mem_insert.1 hi).resolve_left hik)
        · by_cases hik : i = k
          · subst hik; rcases hc with rfl | rfl <;> simp
          · rw [Function.update_of_ne hik]; exact t2 i
      rcases le_total (hfEnergy Z (scφ t0' φ) (scg t0' g)) (hfEnergy Z (scφ t1' φ) (scg t1' g)) with hle | hle
      · refine ⟨t0', (good 0 (Or.inl rfl)).1, (good 0 (Or.inl rfl)).2, le_trans ?_ t3⟩
        nlinarith
      · refine ⟨t1', (good 1 (Or.inr rfl)).1, (good 1 (Or.inr rfl)).2, le_trans ?_ t3⟩
        nlinarith
  obtain ⟨t, t1, _, t3⟩ := key Finset.univ
  exact ⟨t, fun i => t1 i (Finset.mem_univ i), t3⟩
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- inner product of spinor functions -/
noncomputable def ip (a b : E3 → Fin 2 → ℂ) : ℂ := ∑ σ, ∫ x, conj (a x σ) * b x σ

lemma ip_self (a : E3 → Fin 2 → ℂ) : ip a a = ((∑ σ, ∫ x, ‖a x σ‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ip_conj (a b : E3 → Fin 2 → ℂ) : conj (ip a b) = ip b a := by
  unfold ip
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj]; ring

/-! ### Change of basis in the span of the orbitals -/

variable {N : ℕ}

noncomputable def rφ (U : Fin N → Fin N → ℂ) (φ : Fin N → E3 → Fin 2 → ℂ) : Fin N → E3 → Fin 2 → ℂ :=
  fun i x σ => ∑ j, U i j * φ j x σ
noncomputable def rg (U : Fin N → Fin N → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
  fun i σ α x => ∑ j, U i j * g j σ α x

lemma h1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero', fun _ => MemLp.zero', ?_⟩
  intro ψ _ _ α
  simp

lemma h1_add {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (h' : IsH1 f' g') :
    IsH1 (fun x => f x + f' x) (fun α x => g α x + g' α x) := by
  have := h1_sub h (h1_smul h' (-1))
  have e1 : (fun x => f x + f' x) = fun x => f x - -1 * f' x := by funext x; ring
  have e2 : (fun α x => g α x + g' α x) = fun α x => g α x - -1 * g' α x := by funext α x; ring
  rw [e1, e2]; exact this

lemma h1_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} {g : ι → Fin 3 → E3 → ℂ} (h : ∀ i, IsH1 (f i) (g i)) :
    IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h1_add (h a) ih

lemma rot_fam {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (U : Fin N → Fin N → ℂ) :
    Fam (rφ U φ) (rg U g) := fun i σ => h1_sum Finset.univ fun j => h1_smul (h j σ) (U i j)

lemma rot_sum {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) (a b : Fin N → ℂ) :
    ∑ i, (∑ j, U i j * a j) * conj (∑ k, U i k * b k) = ∑ j, a j * conj (b j) := by
  have e : ∀ i, (∑ j, U i j * a j) * conj (∑ k, U i k * b k) = ∑ j, ∑ k, (U i j * conj (U i k)) * (a j * conj (b k)) := by
    intro i
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hU, ite_mul, one_mul, zero_mul]
  simp

lemma rot_sq {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) (a : Fin N → ℂ) :
    ∑ i, ‖∑ j, U i j * a j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have h := rot_sum hU a a
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma rot_dm {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) (σ : Fin 2) (y : E3) (τ : Fin 2) :
    densityMatrix (rφ U φ) x σ y τ = densityMatrix φ x σ y τ :=
  rot_sum hU (fun j => φ j x σ) fun j => φ j y τ

lemma rot_density {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) : density (rφ U φ) x = density φ x := by
  unfold density
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ‖φ i x σ‖ ^ 2)]
  exact Finset.sum_congr rfl fun σ _ => rot_sq hU fun j => φ j x σ

theorem rot_energy {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ) :
    hfEnergy Z (rφ U φ) (rg U g) = hfEnergy Z φ g := by
  have hr := rot_fam h U
  rw [energy_eq hr, energy_eq h]
  have hD : DD (rφ U φ) = DD φ := by
    unfold DD
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold WW
    simp only [rot_dm hU, rot_density hU]
  have hT : TT (rg U g) = TT g := by
    unfold TT kin
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ∑ α, ∫ x, ‖g i σ α x‖ ^ 2)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i α => ∫ x, ‖g i σ α x‖ ^ 2)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← integral_finsetSum _ fun i _ => sq_int ((hr i σ).2.1 α), ← integral_finsetSum _ fun i _ => sq_int ((h i σ).2.1 α)]
    exact integral_congr_ae (Eventually.of_forall fun x => rot_sq hU fun j => g j σ α x)
  have hA : AA (rφ U φ) = AA φ := by
    unfold AA
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_finsetSum _ fun i _ => nuc_int (hr i σ), ← integral_finsetSum _ fun i _ => nuc_int (h i σ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.sum_div]
    congr 1
    exact rot_sq hU fun j => φ j x σ
  rw [hD, hT, hA]

lemma ip_rot {φ φ' : Fin N → E3 → Fin 2 → ℂ} (h : ∀ i σ, MemLp (fun x => φ i x σ) 2) (h' : ∀ i σ, MemLp (fun x => φ' i x σ) 2)
    (U V : Fin N → Fin N → ℂ) (i k : Fin N) :
    ip (rφ U φ i) (rφ V φ' k) = ∑ j, ∑ l, conj (U i j) * V k l * ip (φ j) (φ' l) := by
  unfold ip rφ
  have e : ∀ σ, ∫ x, conj (∑ j, U i j * φ j x σ) * ∑ l, V k l * φ' l x σ =
      ∑ j, ∑ l, conj (U i j) * V k l * ∫ x, conj (φ j x σ) * φ' l x σ := by
    intro σ
    have e1 : ∀ x, conj (∑ j, U i j * φ j x σ) * ∑ l, V k l * φ' l x σ =
        ∑ j, ∑ l, conj (U i j) * V k l * (conj (φ j x σ) * φ' l x σ) := by
      intro x
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    have ii : ∀ j l, Integrable fun x => conj (U i j) * V k l * (conj (φ j x σ) * φ' l x σ) := fun j l =>
      (mul_int (h j σ) (h' l σ)).const_mul _
    simp only [e1]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => ii j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => ii j l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- diagonalising the Gram matrix -/
theorem diagonalise (φ : Fin N → E3 → Fin 2 → ℂ) (h : ∀ i σ, MemLp (fun x => φ i x σ) 2) :
    ∃ U : Fin N → Fin N → ℂ, (∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) ∧
      (∀ i k, ∑ j, conj (U i j) * U k j = if i = k then 1 else 0) ∧
      ∀ i k, i ≠ k → ip (rφ U φ i) (rφ U φ k) = 0 := by
  classical
  let G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ip (φ i) (φ j)
  have hG : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact ip_conj _ _
  let V := hG.eigenvectorUnitary
  have d := hG.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at d
  have v1 : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.coe_mul_star_self V
  have v2 : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.coe_star_mul_self V
  refine ⟨fun i j => (V : Matrix (Fin N) (Fin N) ℂ) j i, fun j k => ?_, fun i k => ?_, fun i k hik => ?_⟩
  · have := congrFun (congrFun v1 j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · have := congrFun (congrFun v2 i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · rw [ip_rot h h]
    have := congrFun (congrFun d i) k
    rw [Matrix.diagonal_apply_ne _ hik, Matrix.mul_apply] at this
    rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, Matrix.star_apply, Matrix.of_apply]
    show _ = conj _ * _ * _
    ring
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- a compactly supported `C¹` function is in `H¹` with its classical gradient -/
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

lemma dim3 : Module.finrank ℝ E3 = 3 := by simp

/-- spreading out a function by a factor `L` -/
lemma scale {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (s : HasCompactSupport F) {L : ℝ} (hL : 0 < L) :
    IsH1 (fun x => F (L⁻¹ • x)) (pd fun x => F (L⁻¹ • x)) ∧
      ∫ x, ‖F (L⁻¹ • x)‖ ^ 2 = L ^ 3 * ∫ x, ‖F x‖ ^ 2 ∧ kin (pd fun x => F (L⁻¹ • x)) = L * kin (pd F) := by
  have hi : L⁻¹ ≠ 0 := (inv_pos.2 hL).ne'
  have c' : ContDiff ℝ 1 fun x => F (L⁻¹ • x) := c.comp (contDiff_const_smul _)
  have s' : HasCompactSupport fun x => F (L⁻¹ • x) := s.comp_homeomorph (Homeomorph.smulOfNeZero _ hi)
  have d : ∀ α x, pd (fun x => F (L⁻¹ • x)) α x = (L⁻¹ : ℝ) • pd F α (L⁻¹ • x) := by
    intro α x
    have h1 : HasFDerivAt (fun x : E3 => L⁻¹ • x) (L⁻¹ • ContinuousLinearMap.id ℝ E3) x := (L⁻¹ • ContinuousLinearMap.id ℝ E3).hasFDerivAt
    have h2 := ((c.differentiable one_ne_zero) (L⁻¹ • x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun x => F (L⁻¹ • x)) x = _ := h2.fderiv
    unfold pd
    rw [h3]
    simp
  have sc : ∀ f : E3 → ℝ, ∫ x, f (L⁻¹ • x) = L ^ 3 * ∫ x, f x := by
    intro f
    rw [Measure.integral_comp_inv_smul_of_nonneg volume f hL.le, dim3, smul_eq_mul]
  refine ⟨c1_h1 c' s', sc fun x => ‖F x‖ ^ 2, ?_⟩
  unfold kin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have e1 : ∀ x, ‖pd (fun x => F (L⁻¹ • x)) α x‖ ^ 2 = (L⁻¹) ^ 2 * ‖pd F α (L⁻¹ • x)‖ ^ 2 := by
    intro x
    rw [d, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [e1]
  rw [integral_const_mul, sc fun x => ‖pd F α x‖ ^ 2]
  field_simp

/-- a fixed bump and its shifted copies, which have disjoint supports -/
noncomputable def bu : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
noncomputable def bb (j : ℕ) (x : E3) : ℂ := ((bu (x - (3 * j : ℝ) • e 0) : ℝ) : ℂ)

lemma bb_c1 (j : ℕ) : ContDiff ℝ 1 (bb j) :=
  Complex.ofRealCLM.contDiff.comp (bu.contDiff.comp (contDiff_id.sub contDiff_const))

lemma bb_supp (j : ℕ) {x : E3} (h : x ∉ Metric.closedBall ((3 * j : ℝ) • e 0) 1) : bb j =ᶠ[𝓝 x] fun _ => 0 := by
  have ho : IsOpen (Metric.closedBall ((3 * j : ℝ) • e 0) 1)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [ho.mem_nhds h] with y hy
  unfold bb
  have : bu (y - (3 * j : ℝ) • e 0) = 0 := by
    refine bu.zero_of_le_dist ?_
    have : ¬ dist y ((3 * j : ℝ) • e 0) ≤ 1 := hy
    rw [dist_zero_right, ← dist_eq_norm]
    exact (not_le.1 this).le
  rw [this]; simp

lemma bb_cs (j : ℕ) : HasCompactSupport (bb j) := by
  refine HasCompactSupport.intro (isCompact_closedBall ((3 * j : ℝ) • e 0) 1) fun x hx => ?_
  exact (bb_supp j hx).eq_of_nhds

lemma bb_disj {i j : ℕ} (hij : i ≠ j) (x : E3) :
    x ∉ Metric.closedBall ((3 * i : ℝ) • e 0) 1 ∨ x ∉ Metric.closedBall ((3 * j : ℝ) • e 0) 1 := by
  by_contra h
  push Not at h
  have h1 : dist x ((3 * i : ℝ) • e 0) ≤ 1 := h.1
  have h2 : dist x ((3 * j : ℝ) • e 0) ≤ 1 := h.2
  have h3 : dist ((3 * i : ℝ) • e 0) ((3 * j : ℝ) • e 0) ≤ 2 := by
    have := dist_triangle_left ((3 * i : ℝ) • e 0) ((3 * j : ℝ) • e 0) x
    linarith
  rw [dist_eq_norm, ← sub_smul, norm_smul] at h3
  have h4 : ‖e 0‖ = 1 := by simp [e]
  rw [h4, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  have h5 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
    exact_mod_cast this
  linarith

/-- all shifted bumps have the same norms -/
lemma bb_norm (j : ℕ) : ∫ x, ‖bb j x‖ ^ 2 = ∫ x, ‖bb 0 x‖ ^ 2 := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure E3)) (fun x => ‖((bu x : ℝ) : ℂ)‖ ^ 2)
  have := (h ((3 * j : ℝ) • e 0)).trans (h ((3 * (0 : ℕ) : ℝ) • e 0)).symm
  exact this

lemma bb_kin (j : ℕ) (α : Fin 3) : ∫ x, ‖pd (bb j) α x‖ ^ 2 = ∫ x, ‖pd (bb 0) α x‖ ^ 2 := by
  have hd : ∀ j x, pd (bb j) α x = pd (fun x => ((bu x : ℝ) : ℂ)) α (x - (3 * j : ℝ) • e 0) := by
    intro j x
    unfold pd
    have : bb j = fun x => (fun x => ((bu x : ℝ) : ℂ)) (x - (3 * j : ℝ) • e 0) := rfl
    rw [this]
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun x => ((bu x : ℝ) : ℂ)) (x := x) (-((3 * j : ℝ) • e 0))
    simp only [← sub_eq_add_neg] at h
    rw [h]
  simp only [hd]
  have h := integral_sub_right_eq_self (μ := (volume : Measure E3)) (fun x => ‖pd (fun x => ((bu x : ℝ) : ℂ)) α x‖ ^ 2)
  exact (h ((3 * j : ℝ) • e 0)).trans (h ((3 * (0 : ℕ) : ℝ) • e 0)).symm

lemma bb_pos : 0 < ∫ x, ‖bb 0 x‖ ^ 2 := by
  have c : Continuous fun x => ‖bb 0 x‖ ^ 2 := (bb_c1 0).continuous.norm.pow 2
  have i : Integrable fun x => ‖bb 0 x‖ ^ 2 := sq_int ((bb_c1 0).continuous.memLp_of_hasCompactSupport (bb_cs 0))
  refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ (fun _ => by positivity) ?_
  · exact (bb_cs 0).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  · have : bu (0 : E3) = 1 := bu.one_of_mem_closedBall (by simp [bu])
    simp [bb, this]

lemma sum_disj {ι : Type*} [Fintype ι] (a : ι → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  by_cases h0 : ∀ i, a i = 0
  · simp [h0]
  · push Not at h0
    obtain ⟨k, hk⟩ := h0
    have hz : ∀ i, i ≠ k → a i = 0 := fun i hi => (h i k hi).resolve_right hk
    rw [Finset.sum_eq_single k (fun i _ hi => hz i hi) (by simp), Finset.sum_eq_single k (fun i _ hi => by rw [hz i hi]; simp) (by simp)]

/-- combinations of the shifted bumps -/
noncomputable def cmb {n : ℕ} (c : Fin n → ℂ) (x : E3) : ℂ := ∑ j : Fin n, c j * bb j x

lemma cmb_c1 {n : ℕ} (c : Fin n → ℂ) : ContDiff ℝ 1 (cmb c) :=
  ContDiff.sum fun j _ => contDiff_const.mul (bb_c1 j)
lemma cmb_cs {n : ℕ} (c : Fin n → ℂ) : HasCompactSupport (cmb c) := by
  classical
  have : ∀ s : Finset (Fin n), HasCompactSupport fun x => ∑ j ∈ s, c j * bb j x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (HasCompactSupport.zero : HasCompactSupport (0 : E3 → ℂ))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact HasCompactSupport.add (bb_cs a).mul_left ih
  exact this Finset.univ
lemma cmb_pd {n : ℕ} (c : Fin n → ℂ) (α : Fin 3) (x : E3) : pd (cmb c) α x = ∑ j : Fin n, c j * pd (bb j) α x := by
  have h : HasFDerivAt (cmb c) (∑ j : Fin n, c j • fderiv ℝ (bb j) x) x :=
    HasFDerivAt.fun_sum fun j _ => (((bb_c1 j).differentiable one_ne_zero) x).hasFDerivAt.const_mul (c j)
  unfold pd
  rw [h.fderiv]
  simp

lemma cmb_norm {n : ℕ} (c : Fin n → ℂ) : ∫ x, ‖cmb c x‖ ^ 2 = (∑ j, ‖c j‖ ^ 2) * ∫ x, ‖bb 0 x‖ ^ 2 := by
  have e1 : ∀ x, ‖cmb c x‖ ^ 2 = ∑ j : Fin n, ‖c j‖ ^ 2 * ‖bb j x‖ ^ 2 := by
    intro x
    unfold cmb
    rw [sum_disj]
    · simp only [norm_mul, mul_pow]
    · intro i j hij
      rcases bb_disj (fun h => hij (Fin.ext h)) x with h | h
      · left; rw [(bb_supp _ h).eq_of_nhds, mul_zero]
      · right; rw [(bb_supp _ h).eq_of_nhds, mul_zero]
  simp only [e1]
  have ii : ∀ j : Fin n, Integrable fun x => ‖c j‖ ^ 2 * ‖bb j x‖ ^ 2 := fun j =>
    (sq_int ((bb_c1 j).continuous.memLp_of_hasCompactSupport (bb_cs j))).const_mul _
  rw [integral_finsetSum _ fun j _ => ii j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, bb_norm]

lemma cmb_kin {n : ℕ} (c : Fin n → ℂ) : kin (pd (cmb c)) = (∑ j, ‖c j‖ ^ 2) * kin (pd (bb 0)) := by
  unfold kin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have dz : ∀ (j : ℕ) {x : E3}, x ∉ Metric.closedBall ((3 * j : ℝ) • e 0) 1 → pd (bb j) α x = 0 := by
    intro j x h
    unfold pd
    rw [(bb_supp j h).fderiv_eq]
    simp
  have e1 : ∀ x, ‖pd (cmb c) α x‖ ^ 2 = ∑ j : Fin n, ‖c j‖ ^ 2 * ‖pd (bb j) α x‖ ^ 2 := by
    intro x
    rw [cmb_pd, sum_disj]
    · simp only [norm_mul, mul_pow]
    · intro i j hij
      rcases bb_disj (fun h => hij (Fin.ext h)) x with h | h
      · left; rw [dz _ h, mul_zero]
      · right; rw [dz _ h, mul_zero]
  simp only [e1]
  have ii : ∀ j : Fin n, Integrable fun x => ‖c j‖ ^ 2 * ‖pd (bb j) α x‖ ^ 2 := fun j =>
    (sq_int ((c1_h1 (bb_c1 j) (bb_cs j)).2.1 α)).const_mul _
  rw [integral_finsetSum _ fun j _ => ii j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, bb_kin]

/-- a normalised orbital orthogonal to finitely many given ones, with as little kinetic energy as desired -/
theorem spread {N : ℕ} (χ : Fin N → E3 → ℂ) (hχ : ∀ i, MemLp (χ i) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E3 → ℂ) (gh : Fin 3 → E3 → ℂ), IsH1 h gh ∧ ∫ x, ‖h x‖ ^ 2 = 1 ∧ kin gh ≤ ε ∧
      ∀ i, ∫ x, conj (χ i x) * h x = 0 := by
  set B0 := ∫ x, ‖bb 0 x‖ ^ 2 with hB0
  set B1 := kin (pd (bb 0)) with hB1
  have b0 : 0 < B0 := bb_pos
  have b1 : 0 ≤ B1 := kin_nonneg _
  set L : ℝ := 1 + B1 / (B0 * ε) with hL
  have q0 : 0 ≤ B1 / (B0 * ε) := by positivity
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  -- the orthogonality conditions are `N` linear equations for `N + 1` coefficients
  have mb : ∀ j : ℕ, MemLp (fun x => bb j (L⁻¹ • x)) 2 := fun j => (scale (bb_c1 j) (bb_cs j) L0).1.1
  let A : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun c i => ∑ j : Fin (N + 1), c j * ∫ x, conj (χ i x) * bb j (L⁻¹ • x)
      map_add' := fun c c' => by
        funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hA : ∀ i, ∑ j : Fin (N + 1), c j * ∫ x, conj (χ i x) * bb j (L⁻¹ • x) = 0 := fun i =>
    congrFun (LinearMap.mem_ker.1 hc) i
  set S := ∑ j, ‖c j‖ ^ 2 with hS
  have S0 : 0 < S := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    have : ‖c j‖ ^ 2 ≤ S := Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    have : 0 < ‖c j‖ ^ 2 := by have := norm_pos_iff.2 hj; positivity
    linarith
  obtain ⟨h1, h2, h3⟩ := scale (cmb_c1 c) (cmb_cs c) L0
  rw [cmb_norm, ← hS, ← hB0] at h2
  rw [cmb_kin, ← hS, ← hB1] at h3
  set Q := L ^ 3 * (S * B0) with hQ
  have Q0 : 0 < Q := by positivity
  have nn : ((√Q)⁻¹) ^ 2 = Q⁻¹ := by rw [inv_pow, Real.sq_sqrt Q0.le]
  refine ⟨fun x => (((√Q)⁻¹ : ℝ) : ℂ) * cmb c (L⁻¹ • x), fun α x => (((√Q)⁻¹ : ℝ) : ℂ) * pd (fun x => cmb c (L⁻¹ • x)) α x,
    h1_smul h1 _, ?_, ?_, fun i => ?_⟩
  · simp only [nsq]
    rw [integral_const_mul, h2, nn, inv_mul_cancel₀ Q0.ne']
  · have e1 : kin (fun α x => (((√Q)⁻¹ : ℝ) : ℂ) * pd (fun x => cmb c (L⁻¹ • x)) α x) = Q⁻¹ * (L * (S * B1)) := by
      rw [← h3]
      unfold kin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [nsq]
      rw [integral_const_mul, nn]
    rw [e1]
    have e2 : Q⁻¹ * (L * (S * B1)) = B1 / (L ^ 2 * B0) := by rw [hQ]; field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    have e3 : L * (B0 * ε) = B0 * ε + B1 := by rw [hL]; field_simp
    have e4 : ε * (L ^ 2 * B0) = L * (L * (B0 * ε)) := by ring
    rw [e4, e3]
    have : 0 < B0 * ε := by positivity
    nlinarith
  · have e1 : ∀ x, conj (χ i x) * ((((√Q)⁻¹ : ℝ) : ℂ) * cmb c (L⁻¹ • x)) =
        (((√Q)⁻¹ : ℝ) : ℂ) * ∑ j : Fin (N + 1), c j * (conj (χ i x) * bb j (L⁻¹ • x)) := by
      intro x
      unfold cmb
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    have ii : ∀ j : Fin (N + 1), Integrable fun x => c j * (conj (χ i x) * bb j (L⁻¹ • x)) := fun j =>
      (mul_int (hχ i) (mb j)).const_mul _
    rw [integral_const_mul, integral_finsetSum _ fun j _ => ii j]
    simp only [integral_const_mul]
    rw [hA i, mul_zero]
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

/-- squared norm of an orbital -/
noncomputable def nr (a : E3 → Fin 2 → ℂ) : ℝ := ∑ σ, ∫ x, ‖a x σ‖ ^ 2
lemma nr_nonneg (a : E3 → Fin 2 → ℂ) : 0 ≤ nr a := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
lemma ip_nr (a : E3 → Fin 2 → ℂ) : ip a a = (nr a : ℂ) := ip_self a

/-! ### Filling an empty orbital -/

lemma WW_fill {φ : Fin N → E3 → Fin 2 → ℂ} {k : Fin N} (hk : ∀ x σ, φ k x σ = 0) (h : E3 → Fin 2 → ℂ) (z : E3 × E3) :
    WW (Function.update φ k h) z ≤ WW φ z +
      2 * (density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 + (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) := by
  classical
  set r : E3 → ℝ := fun x => ∑ σ, ‖h x σ‖ ^ 2 with hr
  have dn : ∀ x, density (Function.update φ k h) x = density φ x + r x := by
    intro x
    unfold density
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add (Finset.univ) (fun i => ∑ σ, ‖φ i x σ‖ ^ 2) (Finset.mem_univ k)]
    have e1 : ∑ i ∈ Finset.univ.erase k, ∑ σ, ‖Function.update φ k h i x σ‖ ^ 2 = ∑ i ∈ Finset.univ.erase k, ∑ σ, ‖φ i x σ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e1, Function.update_self]
    simp [hk, hr]
  have gm : ∀ σ τ, densityMatrix (Function.update φ k h) z.1 σ z.2 τ = densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ) := by
    intro σ τ
    unfold densityMatrix
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add (Finset.univ) (fun i => φ i z.1 σ * conj (φ i z.2 τ)) (Finset.mem_univ k)]
    have e1 : ∑ i ∈ Finset.univ.erase k, Function.update φ k h i z.1 σ * conj (Function.update φ k h i z.2 τ) =
        ∑ i ∈ Finset.univ.erase k, φ i z.1 σ * conj (φ i z.2 τ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e1, Function.update_self]
    simp [hk]
  have r0 : ∀ x, 0 ≤ r x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have d0 := density_nonneg φ
  set A := ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 with hA
  have hA1 : A ≤ density φ z.1 * density φ z.2 := dm_le φ z.1 z.2
  have hp : ∑ σ, ∑ τ, ‖h z.1 σ * conj (h z.2 τ)‖ ^ 2 = r z.1 * r z.2 := by
    simp only [hr, norm_mul, RCLike.norm_conj, mul_pow, Finset.sum_mul_sum]
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  -- the exchange term can only drop by the cross term
  have cross : A + r z.1 * r z.2 - (density φ z.1 * r z.2 + r z.1 * density φ z.2) ≤
      ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ)‖ ^ 2 := by
    have pt : ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) ≤ ‖a + b‖ ^ 2 := by
      intro a b
      have h1 : |‖a‖ - ‖b‖| ≤ ‖a + b‖ := by
        have := abs_norm_sub_norm_le a (-b)
        rwa [norm_neg, sub_neg_eq_add] at this
      have h2 : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a + b‖ ^ 2 := by
        rw [← sq_abs (‖a‖ - ‖b‖)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    have s1 : A + r z.1 * r z.2 - 2 * ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ ≤
        ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ)‖ ^ 2 := by
      rw [hA, ← hp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun τ _ => pt _ _
    have s2 : 2 * ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ ≤
        density φ z.1 * r z.2 + r z.1 * density φ z.2 := by
      set X := ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ with hX
      have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have cs : X ^ 2 ≤ A * (r z.1 * r z.2) := by
        rw [hX, hA, ← hp, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have cs2 : X ^ 2 ≤ (density φ z.1 * density φ z.2) * (r z.1 * r z.2) :=
        cs.trans (mul_le_mul_of_nonneg_right hA1 (mul_nonneg (r0 _) (r0 _)))
      have p1 : 0 ≤ density φ z.1 * r z.2 := mul_nonneg (d0 _) (r0 _)
      have p2 : 0 ≤ r z.1 * density φ z.2 := mul_nonneg (r0 _) (d0 _)
      have cs3 : (2 * X) ^ 2 ≤ (density φ z.1 * r z.2 + r z.1 * density φ z.2) ^ 2 := by
        nlinarith [sq_nonneg (density φ z.1 * r z.2 - r z.1 * density φ z.2)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 cs3
    linarith
  unfold WW
  rw [dn, dn]
  simp only [gm]
  rw [← add_div, mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ dist_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
/-- an empty orbital can be filled at an arbitrarily small cost -/
theorem fill {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) {k : Fin N}
    (hk : ∀ x σ, φ k x σ = 0) (hg : ∀ σ α x, g k σ α x = 0) {Z : ℝ} (hZ : 0 ≤ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E3 → Fin 2 → ℂ) (gh : Fin 2 → Fin 3 → E3 → ℂ), Fam (Function.update φ k h) (Function.update g k gh) ∧
      nr h = 1 ∧ (∀ i, ip (φ i) h = 0) ∧
      hfEnergy Z (Function.update φ k h) (Function.update g k gh) ≤ hfEnergy Z φ g + ε := by
  classical
  set R := ∑ i, nr (φ i) with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun i _ => nr_nonneg _
  -- choose the kinetic energy small enough
  set δ : ℝ := ε / (4 * (R + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨u, gu, u1, u2, u3, u4⟩ := spread (fun i x => φ i x 0) (fun i => (hF i 0).1) (ε := min (δ ^ 2 / 4) ε) (by positivity)
  have u3a : kin gu ≤ δ ^ 2 / 4 := u3.trans (min_le_left _ _)
  have u3b : kin gu ≤ ε := u3.trans (min_le_right _ _)
  set h : E3 → Fin 2 → ℂ := fun x σ => if σ = 0 then u x else 0 with hh
  set gh : Fin 2 → Fin 3 → E3 → ℂ := fun σ α x => if σ = 0 then gu α x else 0 with hgh
  have hH : ∀ σ, IsH1 (fun x => h x σ) (gh σ) := by
    intro σ
    by_cases hσ : σ = 0
    · simp only [hh, hgh, hσ, if_true]; exact u1
    · simp only [hh, hgh, hσ, if_false]; exact h1_zero
  have hF' : Fam (Function.update φ k h) (Function.update g k gh) := by
    intro i σ
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; exact hH σ
    · simp only [Function.update_of_ne hi]; exact hF i σ
  have rh : ∀ x, ∑ σ, ‖h x σ‖ ^ 2 = ‖u x‖ ^ 2 := by
    intro x; rw [Fin.sum_univ_two]; simp [hh]
  have nh : nr h = 1 := by
    unfold nr; rw [Fin.sum_univ_two]; simp [hh, u2]
  refine ⟨h, gh, hF', nh, fun i => ?_, ?_⟩
  · unfold ip; rw [Fin.sum_univ_two]
    simp only [hh, if_true, Fin.isValue, one_ne_zero, if_false, mul_zero, integral_zero, add_zero]
    exact u4 i
  · rw [energy_eq hF', energy_eq hF]
    have t1 : TT (Function.update g k gh) = TT g + kin gu := by
      unfold TT
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add (Finset.univ) (fun i => ∑ σ, kin (g i σ)) (Finset.mem_univ k)]
      have e1 : ∑ i ∈ Finset.univ.erase k, ∑ σ, kin (Function.update g k gh i σ) = ∑ i ∈ Finset.univ.erase k, ∑ σ, kin (g i σ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have e2 : ∑ σ, kin (g k σ) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        unfold kin
        simp [hg]
      have e3 : ∑ σ, kin (gh σ) = kin gu := by
        rw [Fin.sum_univ_two]
        have : kin (gh 1) = 0 := by unfold kin; simp [hgh]
        rw [this, add_zero]
        simp [hgh]
      rw [e1, Function.update_self, e2, e3, add_zero]
    have a1 : AA φ ≤ AA (Function.update φ k h) := by
      unfold AA
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => ?_
      by_cases hi : i = k
      · subst hi
        simp only [hk]
        have : 0 ≤ ∫ x, ‖Function.update φ i h i x σ‖ ^ 2 / ‖x‖ := integral_nonneg fun _ => by positivity
        simpa using this
      · rw [Function.update_of_ne hi]
    -- the interaction with the new orbital
    have pr : ∀ i σ, Integrable (fun z : E3 × E3 => ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) ∧
        ∫ z : E3 × E3, ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ (∫ x, ‖φ i x σ‖ ^ 2) * δ := by
      intro i σ
      obtain ⟨j1, j2⟩ := coul_pair (hF i σ).1 u1
      refine ⟨j1, (j2 (1 / (2 * δ)) (by positivity)).trans ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => by positivity)
      rw [u2]
      have : 1 / (2 * δ) * (4 * kin gu) ≤ 1 / (2 * δ) * (4 * (δ ^ 2 / 4)) := by gcongr
      have e1 : 1 / (2 * δ) * (4 * (δ ^ 2 / 4)) = δ / 2 := by field_simp
      have e2 : 1 / (4 * (1 / (2 * δ))) = δ / 2 := by field_simp; norm_num
      linarith
    have e1 : (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) =
        fun z => ∑ i, ∑ σ, ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2 := by
      funext z
      rw [rh]; unfold density
      simp only [Finset.sum_mul, Finset.sum_div]
    have I1 : Integrable (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
      rw [e1]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => (pr i σ).1
    have V1 : ∫ z : E3 × E3, density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ R * δ := by
      rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => (pr i σ).1, hR, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ fun σ _ => (pr i σ).1]
      unfold nr
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun σ _ => (pr i σ).2
    have e2 : (fun z : E3 × E3 => (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) =
        fun z => (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) z.swap := by
      funext z
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [dist_comm, mul_comm]
    have I2 : Integrable (fun z : E3 × E3 => (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
      rw [e2]; exact I1.swap
    have V2 : ∫ z : E3 × E3, (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ R * δ := by
      rw [e2]
      refine le_trans (le_of_eq ?_) V1
      exact integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
        (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2)
    have d1 : DD (Function.update φ k h) ≤ DD φ + 2 * (R * δ + R * δ) := by
      have I12 : Integrable (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 +
          (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := I1.add I2
      have := integral_mono (WW_int hF') ((WW_int hF).add (I12.const_mul 2)) fun z => WW_fill hk h z
      refine this.trans ?_
      have e3 : ∫ z, (WW φ z + 2 * (density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 +
          (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2)) ∂((volume : Measure E3).prod volume) = DD φ +
          2 * ((∫ z : E3 × E3, density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 ∂((volume : Measure E3).prod volume)) +
          ∫ z : E3 × E3, (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume)) := by
        rw [integral_add (WW_int hF) (I12.const_mul 2), integral_const_mul, integral_add I1 I2]
        rfl
      refine (le_of_eq e3).trans ?_
      linarith
    have R1 : R * δ ≤ ε / 4 := by
      have q1 : (R + 1) * δ = ε / 4 := by rw [hδ]; field_simp
      have q2 : R * δ ≤ (R + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) δ0.le
      linarith
    rw [t1]
    have := mul_le_mul_of_nonneg_left a1 hZ
    linarith
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

lemma ip_zero_left {a : E3 → Fin 2 → ℂ} (h : ∀ x σ, a x σ = 0) (b : E3 → Fin 2 → ℂ) : ip a b = 0 := by
  unfold ip; simp [h]

/-- an orbital of norm zero can be removed exactly without raising the energy -/
lemma drop_zero {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) (Z : ℝ) (m : Fin N → ℝ)
    (h01 : ∀ i, m i = 1 ∨ (m i = 0 ∧ nr (φ i) = 0)) :
    hfEnergy Z (scφ m φ) (scg m g) ≤ hfEnergy Z φ g := by
  have hS := sc_fam hF m
  have ae0 : ∀ i, m i = 0 → ∀ σ, ∀ᵐ x, φ i x σ = 0 := by
    intro i hi σ
    have hn : nr (φ i) = 0 := by
      rcases h01 i with h | h
      · rw [h] at hi; exact absurd hi one_ne_zero
      · exact h.2
    have h1 : ∫ x, ‖φ i x σ‖ ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => integral_nonneg fun x => by positivity)).1 hn σ (Finset.mem_univ σ)
      exact this
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => by simp only [Pi.zero_apply]; positivity) (sq_int (hF i σ).1)).1 h1
    filter_upwards [h2] with x hx
    simpa using hx
  have aeq : ∀ i σ, ∀ᵐ x, scφ m φ i x σ = φ i x σ := by
    intro i σ
    rcases h01 i with h | h
    · refine Eventually.of_forall fun x => ?_
      unfold scφ; rw [h]; simp
    · filter_upwards [ae0 i h.1 σ] with x hx
      unfold scφ; rw [hx, mul_zero]
  have aall : ∀ᵐ x, ∀ i σ, scφ m φ i x σ = φ i x σ := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; exact aeq i
  rw [energy_eq hS, energy_eq hF]
  have hT : TT (scg m g) ≤ TT g := by
    rw [TT_sc]
    unfold TT
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ ∑ σ, kin (g i σ) := Finset.sum_nonneg fun _ _ => kin_nonneg _
    rcases h01 i with h | ⟨h, _⟩
    · rw [h]; simp
    · rw [h]; simpa using this
  have hA : AA (scφ m φ) = AA φ := by
    unfold AA
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [aeq i σ] with x hx
    rw [hx]
  have hD : DD (scφ m φ) = DD φ := by
    unfold DD
    refine integral_congr_ae ?_
    have p1 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, scφ m φ i z.1 σ = φ i z.1 σ :=
      Measure.quasiMeasurePreserving_fst.ae aall
    have p2 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, scφ m φ i z.2 σ = φ i z.2 σ :=
      Measure.quasiMeasurePreserving_snd.ae aall
    filter_upwards [p1, p2] with z h1 h2
    unfold WW density densityMatrix
    simp only [h1, h2]
  rw [hA, hD]
  linarith

/-- removing one identically vanishing orbital -/
lemma remove_one {M : ℕ} {φ : Fin (M + 1) → E3 → Fin 2 → ℂ} {g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ} {k : Fin (M + 1)}
    (hF : Fam φ g) (hk : ∀ x σ, φ k x σ = 0) (hg : ∀ σ α x, g k σ α x = 0) (Z : ℝ) :
    Fam (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) ∧
      hfEnergy Z (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) = hfEnergy Z φ g := by
  have hF' : Fam (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) := fun i σ => hF _ σ
  refine ⟨hF', ?_⟩
  have d : ∀ x, density (fun i => φ (k.succAbove i)) x = density φ x := by
    intro x; unfold density
    rw [Fin.sum_univ_succAbove _ k]; simp [hk]
  have dm : ∀ x σ y τ, densityMatrix (fun i => φ (k.succAbove i)) x σ y τ = densityMatrix φ x σ y τ := by
    intro x σ y τ; unfold densityMatrix
    rw [Fin.sum_univ_succAbove _ k]; simp [hk]
  rw [energy_eq hF', energy_eq hF]
  have hD : DD (fun i => φ (k.succAbove i)) = DD φ := by
    unfold DD WW; simp only [d, dm]
  have hT : TT (fun i => g (k.succAbove i)) = TT g := by
    unfold TT
    rw [Fin.sum_univ_succAbove (fun i => ∑ σ, kin (g i σ)) k]
    have : ∑ σ, kin (g k σ) = 0 := Finset.sum_eq_zero fun σ _ => by unfold kin; simp [hg]
    rw [this, zero_add]
  have hA : AA (fun i => φ (k.succAbove i)) = AA φ := by
    unfold AA
    rw [Fin.sum_univ_succAbove (fun i => ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖) k]
    have : ∑ σ, ∫ x, ‖φ k x σ‖ ^ 2 / ‖x‖ = 0 := Finset.sum_eq_zero fun σ _ => by simp [hk]
    rw [this, zero_add]
  rw [hD, hT, hA]

lemma admissible_iff (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) :
    IsAdmissible φ g ↔ Fam φ g ∧ ∀ i j, ip (φ i) (φ j) = if i = j then 1 else 0 := Iff.rfl

/-- if some orbital is empty, the energy is at least the lower bound for one electron fewer -/
theorem with_hole {M : ℕ} {Z b : ℝ} (hZ : 0 ≤ Z)
    (hb : ∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g → b ≤ hfEnergy Z φ g) :
    ∀ (n : ℕ) (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ) (S : Finset (Fin (M + 1))),
      S.card = n + 1 → Fam φ g → (∀ i ∈ S, (∀ x σ, φ i x σ = 0) ∧ ∀ σ α x, g i σ α x = 0) →
      (∀ i ∉ S, ip (φ i) (φ i) = 1) → (∀ i j, i ≠ j → ip (φ i) (φ j) = 0) → b ≤ hfEnergy Z φ g := by
  classical
  intro n
  induction n with
  | zero =>
    intro φ g S hS hF h0 h1 ho
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hS
    obtain ⟨hk, hg⟩ := h0 k (by simp)
    obtain ⟨hF', he⟩ := remove_one hF hk hg Z
    rw [← he]
    refine hb _ _ ((admissible_iff _ _).2 ⟨hF', fun i j => ?_⟩)
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact h1 _ (by simp [Fin.succAbove_ne])
    · rw [if_neg hij]
      exact ho _ _ fun h => hij (Fin.succAbove_right_injective h)
  | succ n ih =>
    intro φ g S hS hF h0 h1 ho
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k, hk⟩ := hne
    obtain ⟨hk0, hg0⟩ := h0 k hk
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h, gh, hF', hn, hort, hE⟩ := fill hF hk0 hg0 hZ hε
    refine le_trans ?_ hE
    refine ih _ _ (S.erase k) (by rw [Finset.card_erase_of_mem hk, hS]; rfl) hF' ?_ ?_ ?_
    · intro i hi
      have hik := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hik, Function.update_of_ne hik]
      exact h0 i (Finset.mem_of_mem_erase hi)
    · intro i hi
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, ip_nr, hn]; simp
      · rw [Function.update_of_ne hik]
        exact h1 i fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
    · intro i j hij
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij), ← ip_conj, hort, map_zero]
      · by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self, Function.update_of_ne hik]; exact hort i
        · rw [Function.update_of_ne hik, Function.update_of_ne hjk]; exact ho i j hij

/-- energies control the kinetic energy -/
lemma energy_lower {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) {Z : ℝ} (hZ : 1 ≤ Z)
    (h1 : ∀ i, nr (φ i) = 1) : TT g / 4 - 4 * Z ^ 2 * N ≤ hfEnergy Z φ g := by
  have hZ0 : 0 < Z := by linarith
  have hA : AA φ ≤ 1 / (16 * Z) * (4 * TT g) + N * (4 * Z) := by
    unfold AA TT
    have e : ∀ i σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ ≤ 1 / (16 * Z) * (4 * kin (g i σ)) + (∫ x, ‖φ i x σ‖ ^ 2) * (4 * Z) := by
      intro i σ
      have := (coulomb (hF i σ) 0).2 (1 / (16 * Z)) (by positivity)
      simp only [sub_zero] at this
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    calc ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖
        ≤ ∑ i, ∑ σ, (1 / (16 * Z) * (4 * kin (g i σ)) + (∫ x, ‖φ i x σ‖ ^ 2) * (4 * Z)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => e i σ
      _ = 1 / (16 * Z) * (4 * ∑ i, ∑ σ, kin (g i σ)) + (∑ i, nr (φ i)) * (4 * Z) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
      _ = _ := by simp only [h1]; simp
  rw [energy_eq hF]
  have hD := DD_nonneg φ
  have := mul_le_mul_of_nonneg_left hA hZ0.le
  have e1 : Z * (1 / (16 * Z) * (4 * TT g) + N * (4 * Z)) = TT g / 4 + 4 * Z ^ 2 * N := by field_simp; ring
  rw [e1] at this
  linarith
end HE
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

/-- the interaction energy is lower semicontinuous under almost everywhere convergence -/
lemma DD_fatou {φn : ℕ → Fin N → E3 → Fin 2 → ℂ} {gn : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hn : ∀ n, Fam (φn n) (gn n))
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g)
    (ae : ∀ i σ, ∀ᵐ x, Tendsto (fun n => φn n i x σ) atTop (𝓝 (φ i x σ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, DD φ ≤ DD (φn n) + ε := by
  by_cases hs : DD φ ≤ ε
  · exact Eventually.of_forall fun n => by have := DD_nonneg (φn n); linarith
  have hs' := not_le.1 hs
  have aall : ∀ᵐ x, ∀ i σ, Tendsto (fun n => φn n i x σ) atTop (𝓝 (φ i x σ)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; exact ae i
  have lim : ∀ᵐ z ∂((volume : Measure E3).prod volume), Tendsto (fun n => ENNReal.ofReal (WW (φn n) z)) atTop
      (𝓝 (ENNReal.ofReal (WW φ z))) := by
    have p1 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, Tendsto (fun n => φn n i z.1 σ) atTop (𝓝 (φ i z.1 σ)) :=
      Measure.quasiMeasurePreserving_fst.ae aall
    have p2 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, Tendsto (fun n => φn n i z.2 σ) atTop (𝓝 (φ i z.2 σ)) :=
      Measure.quasiMeasurePreserving_snd.ae aall
    filter_upwards [p1, p2] with z h1 h2
    refine ENNReal.tendsto_ofReal ?_
    have d1 : Tendsto (fun n => density (φn n) z.1) atTop (𝓝 (density φ z.1)) := by
      unfold density
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => (h1 i σ).norm.pow 2
    have d2 : Tendsto (fun n => density (φn n) z.2) atTop (𝓝 (density φ z.2)) := by
      unfold density
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => (h2 i σ).norm.pow 2
    have d3 : ∀ σ τ, Tendsto (fun n => densityMatrix (φn n) z.1 σ z.2 τ) atTop (𝓝 (densityMatrix φ z.1 σ z.2 τ)) := by
      intro σ τ
      unfold densityMatrix
      exact tendsto_finsetSum _ fun i _ => (h1 i σ).mul ((Complex.continuous_conj.tendsto _).comp (h2 i τ))
    unfold WW
    exact ((d1.mul d2).sub (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => (d3 σ τ).norm.pow 2)).div_const _
  have eq : ∀ {ψ : Fin N → E3 → Fin 2 → ℂ} {γ : Fin N → Fin 2 → Fin 3 → E3 → ℂ}, Fam ψ γ →
      ENNReal.ofReal (DD ψ) = ∫⁻ z, ENNReal.ofReal (WW ψ z) ∂((volume : Measure E3).prod volume) := fun h =>
    ofReal_integral_eq_lintegral_ofReal (WW_int h) (Eventually.of_forall fun z => WW_nonneg _ z)
  have fat : ENNReal.ofReal (DD φ) ≤ liminf (fun n => ENNReal.ofReal (DD (φn n))) atTop := by
    calc ENNReal.ofReal (DD φ) = ∫⁻ z, ENNReal.ofReal (WW φ z) ∂((volume : Measure E3).prod volume) := eq hF
      _ = ∫⁻ z, liminf (fun n => ENNReal.ofReal (WW (φn n) z)) atTop ∂((volume : Measure E3).prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [lim] with z hz
          exact hz.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (WW (φn n) z) ∂((volume : Measure E3).prod volume)) atTop :=
          lintegral_liminf_le' fun n => (WW_int (hn n)).1.aemeasurable.ennreal_ofReal
      _ = _ := by simp only [eq (hn _)]
  have lt : ENNReal.ofReal (DD φ - ε) < ENNReal.ofReal (DD φ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf (lt.trans_le fat)] with n h
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h
  linarith

lemma Wk.sum {ι : Type*} [Fintype ι] {u : ι → ℕ → E3 → ℂ} {v : ι → E3 → ℂ} (hu : ∀ i n, MemLp (u i n) 2) (hv : ∀ i, MemLp (v i) 2)
    (h : ∀ i, Wk (u i) (v i)) (c : ι → ℂ) : Wk (fun n x => ∑ i, c i * u i n x) fun x => ∑ i, c i * v i x := by
  intro q hq
  have e : ∀ w : ι → E3 → ℂ, (∀ i, MemLp (w i) 2) → ∫ x, conj (q x) * ∑ i, c i * w i x = ∑ i, c i * ∫ x, conj (q x) * w i x := by
    intro w hw
    have e1 : ∀ x, conj (q x) * ∑ i, c i * w i x = ∑ i, c i * (conj (q x) * w i x) := by
      intro x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => (mul_int hq (hw i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [e v hv]
  refine (tendsto_finsetSum Finset.univ fun i _ => (h i q hq).const_mul (c i)).congr fun n => ?_
  exact (e (fun i => u i n) fun i => hu i n).symm

lemma ip_sc (m m' : Fin N → ℝ) (φ φ' : Fin N → E3 → Fin 2 → ℂ) (i j : Fin N) :
    ip (scφ m φ i) (scφ m' φ' j) = (m i * m' j : ℝ) * ip (φ i) (φ' j) := by
  unfold ip scφ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  push_cast; ring

lemma nr_sc (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) (i : Fin N) : nr (scφ m φ i) = m i ^ 2 * nr (φ i) := by
  unfold nr scφ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [nsq]
  rw [integral_const_mul]

/-- a minimising sequence has a limit with no larger energy, after rotation an orthogonal family with norms at most one -/
theorem limit_family {Z : ℝ} (hZ : 1 ≤ Z) {φ : ℕ → Fin N → E3 → Fin 2 → ℂ} {g : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (had : ∀ n, IsAdmissible (φ n) (g n)) {E0 E : ℝ} (hb : ∀ n, hfEnergy Z (φ n) (g n) ≤ E0)
    (ht : Tendsto (fun n => hfEnergy Z (φ n) (g n)) atTop (𝓝 E)) :
    ∃ (ψ : Fin N → E3 → Fin 2 → ℂ) (γ : Fin N → Fin 2 → Fin 3 → E3 → ℂ), Fam ψ γ ∧ (∀ i j, i ≠ j → ip (ψ i) (ψ j) = 0) ∧
      (∀ i, nr (ψ i) ≤ 1) ∧ hfEnergy Z ψ γ ≤ E := by
  have hF : ∀ n, Fam (φ n) (g n) := fun n => ((admissible_iff _ _).1 (had n)).1
  have ho : ∀ n i j, ip (φ n i) (φ n j) = if i = j then 1 else 0 := fun n => ((admissible_iff _ _).1 (had n)).2
  have n1 : ∀ n i, nr (φ n i) = 1 := by
    intro n i
    have := ho n i i
    rw [ip_nr, if_pos rfl] at this
    exact_mod_cast this
  set C : ℝ := max 1 (4 * (E0 + 4 * Z ^ 2 * N)) with hC
  have c0 : ∀ (p : Fin N × Fin 2) n, ∫ x, ‖φ n p.1 x p.2‖ ^ 2 ≤ C := by
    intro p n
    have : ∫ x, ‖φ n p.1 x p.2‖ ^ 2 ≤ nr (φ n p.1) :=
      Finset.single_le_sum (f := fun σ => ∫ x, ‖φ n p.1 x σ‖ ^ 2) (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ p.2)
    rw [n1] at this
    exact this.trans (le_max_left _ _)
  have c1 : ∀ (p : Fin N × Fin 2) n, kin (g n p.1 p.2) ≤ C := by
    intro p n
    have h1 : kin (g n p.1 p.2) ≤ TT (g n) := by
      unfold TT
      refine (Finset.single_le_sum (f := fun σ => kin (g n p.1 σ)) (fun _ _ => kin_nonneg _) (Finset.mem_univ p.2)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ σ, kin (g n i σ)) (fun _ _ => Finset.sum_nonneg fun _ _ => kin_nonneg _) (Finset.mem_univ p.1)
    have h2 := energy_lower (hF n) hZ (n1 n)
    have h3 := hb n
    refine le_trans ?_ (le_max_right _ _)
    linarith
  obtain ⟨k, v, w, hk, hH, wv, ww, ae, nuc⟩ := compactness (ι := Fin N × Fin 2) (fun p n x => φ n p.1 x p.2) (fun p n => g n p.1 p.2)
    (fun p n => hF n p.1 p.2) C c0 c1
  set v' : Fin N → E3 → Fin 2 → ℂ := fun i x σ => v (i, σ) x with hv'
  set w' : Fin N → Fin 2 → Fin 3 → E3 → ℂ := fun i σ => w (i, σ) with hw'
  have hFv : Fam v' w' := fun i σ => hH (i, σ)
  -- the limit has energy at most `E`
  have hE : hfEnergy Z v' w' ≤ E := by
    have hs := ht.comp hk.tendsto_atTop
    set τ : ℕ → ℝ := fun n => ∑ i, ∑ σ, ∑ α, (2 * (∫ x, conj (w' i σ α x) * g (k n) i σ α x).re - ∫ x, ‖w' i σ α x‖ ^ 2) with hτ
    have t1 : ∀ n, τ n ≤ TT (g (k n)) := fun n => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun α _ =>
      sq_lower ((hFv i σ).2.1 α) ((hF (k n) i σ).2.1 α)
    have t2 : Tendsto τ atTop (𝓝 (TT w')) := by
      have : TT w' = ∑ i, ∑ σ, ∑ α, (2 * (∫ x, conj (w' i σ α x) * w' i σ α x).re - ∫ x, ‖w' i σ α x‖ ^ 2) := by
        unfold TT kin
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
        have e : ∫ x, conj (w' i σ α x) * w' i σ α x = ((∫ x, ‖w' i σ α x‖ ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [e, Complex.ofReal_re]; ring
      rw [this]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun α _ => ?_
      exact (((Complex.continuous_re.tendsto _).comp (ww (i, σ) α _ ((hFv i σ).2.1 α))).const_mul 2).sub_const _
    have a2 : Tendsto (fun n => AA (φ (k n))) atTop (𝓝 (AA v')) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => nuc (i, σ)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have dd := DD_fatou (fun n => hF (k n)) hFv (fun i σ => ae (i, σ)) hε
    have lower : Tendsto (fun n => τ n / 2 - Z * AA (φ (k n)) + (DD v' - ε) / 2) atTop (𝓝 (TT w' / 2 - Z * AA v' + (DD v' - ε) / 2)) :=
      ((t2.div_const 2).sub (a2.const_mul Z)).add_const _
    have fin : TT w' / 2 - Z * AA v' + (DD v' - ε) / 2 ≤ E := by
      refine le_of_tendsto_of_tendsto lower hs ?_
      filter_upwards [dd] with n hn
      simp only [Function.comp]
      rw [energy_eq (hF (k n))]
      have := t1 n
      linarith
    rw [energy_eq hFv]
    linarith
  -- rotate
  obtain ⟨U, u1, u2, u3⟩ := diagonalise v' fun i σ => (hFv i σ).1
  refine ⟨rφ U v', rg U w', rot_fam hFv U, u3, fun i => ?_, (le_of_eq (rot_energy u1 hFv Z)).trans hE⟩
  set a := rφ U v' i with ha
  have ma : ∀ σ, MemLp (fun x => a x σ) 2 := fun σ => (rot_fam hFv U i σ).1
  have nb : ∀ n, nr (rφ U (φ (k n)) i) = 1 := by
    intro n
    have h1 := ip_rot (fun i σ => (hF (k n) i σ).1) (fun i σ => (hF (k n) i σ).1) U U i i
    simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [u2 i i, if_pos rfl, ip_nr] at h1
    exact_mod_cast h1
  have low : ∀ n, 2 * (ip a (rφ U (φ (k n)) i)).re - nr a ≤ 1 := by
    intro n
    rw [← nb n]
    unfold ip nr
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun σ _ => sq_lower (ma σ) (rot_fam (hF (k n)) U i σ).1
  have tl : Tendsto (fun n => ip a (rφ U (φ (k n)) i)) atTop (𝓝 (ip a a)) := by
    unfold ip
    refine tendsto_finsetSum _ fun σ _ => ?_
    exact Wk.sum (fun j n => (hF (k n) j σ).1) (fun j => (hFv j σ).1) (fun j => wv (j, σ)) (fun j => U i j) _ (ma σ)
  have tl2 := (((Complex.continuous_re.tendsto _).comp tl).const_mul 2).sub_const (nr a)
  have := le_of_tendsto' tl2 low
  rw [ip_nr, Complex.ofReal_re] at this
  linarith

/-- strict binding gives a minimiser -/
theorem binding (M : ℕ) (Z a b : ℝ) (hM : 1 ≤ M) (hZ : Z = (M : ℝ)) (hab : a < b)
    (hup : ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧ hfEnergy Z φ g ≤ a)
    (hlow : ∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g → b ≤ hfEnergy Z φ g) :
    ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      ∀ (φ' : Fin (M + 1) → E3 → Fin 2 → ℂ) (g' : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ),
        IsAdmissible φ' g' → hfEnergy Z φ g ≤ hfEnergy Z φ' g' := by
  classical
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact_mod_cast hM
  set S : Set ℝ := {E | ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧ hfEnergy Z φ g = E} with hS
  obtain ⟨φa, ga, ha1, ha2⟩ := hup
  have hne : S.Nonempty := ⟨_, φa, ga, ha1, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨-(4 * Z ^ 2 * (M + 1 : ℕ)), ?_⟩
    rintro E ⟨φ, g, h, rfl⟩
    obtain ⟨hF, ho⟩ := (admissible_iff _ _).1 h
    have n1 : ∀ i, nr (φ i) = 1 := fun i => by
      have := ho i i
      rw [ip_nr, if_pos rfl] at this
      exact_mod_cast this
    have := energy_lower hF hZ1 n1
    have := TT_nonneg g
    linarith
  obtain ⟨u, hanti, htend, hmem⟩ := exists_seq_tendsto_sInf hne hbd
  choose φ g had hen using hmem
  obtain ⟨ψ, γ, hF, horth, hnr, hE⟩ := limit_family (Z := Z) hZ1 had (E0 := u 0) (E := sInf S)
    (fun n => by rw [hen]; exact hanti (Nat.zero_le n)) (by simpa only [hen] using htend)
  -- normalised orbitals and occupation numbers
  set s : Fin (M + 1) → ℝ := fun i => if nr (ψ i) = 0 then 1 else √(nr (ψ i)) with hs
  have s0 : ∀ i, 0 < s i := by
    intro i; simp only [hs]
    split_ifs with h
    · exact one_pos
    · exact Real.sqrt_pos.2 (lt_of_le_of_ne (nr_nonneg _) (Ne.symm h))
  have s1 : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
    intro i
    refine ⟨(s0 i).le, ?_⟩
    simp only [hs]
    split_ifs with h
    · exact le_rfl
    · exact Real.sqrt_le_one.2 (hnr i)
  set f := scφ (fun i => (s i)⁻¹) ψ with hf
  set gf := scg (fun i => (s i)⁻¹) γ with hgf
  have hFf : Fam f gf := sc_fam hF _
  have back1 : scφ s f = ψ := by
    funext i x σ
    simp only [hf, scφ]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (s0 i).ne']; simp
  have back2 : scg s gf = γ := by
    funext i σ α x
    simp only [hgf, scg]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (s0 i).ne']; simp
  have nf : ∀ i, nr (f i) = 0 ∨ nr (f i) = 1 := by
    intro i
    rw [hf, nr_sc]
    simp only [hs]
    split_ifs with h
    · left; rw [h, mul_zero]
    · right
      rw [inv_pow, Real.sq_sqrt (nr_nonneg _), inv_mul_cancel₀ h]
  obtain ⟨t, t1, t2⟩ := rounding hFf Z s s1
  rw [back1, back2] at t2
  set χ := scφ t f with hχ
  set gχ := scg t gf with hgχ
  have hFχ : Fam χ gχ := sc_fam hFf _
  have nχ : ∀ i, nr (χ i) = 0 ∨ nr (χ i) = 1 := by
    intro i
    rw [hχ, nr_sc]
    rcases t1 i with h | h <;> rcases nf i with h' | h' <;> rw [h, h'] <;> simp
  have oχ : ∀ i j, i ≠ j → ip (χ i) (χ j) = 0 := by
    intro i j hij
    rw [hχ, ip_sc, hf, ip_sc, horth i j hij, mul_zero, mul_zero]
  set m : Fin (M + 1) → ℝ := fun i => if nr (χ i) = 0 then 0 else 1 with hm
  have hm01 : ∀ i, m i = 1 ∨ (m i = 0 ∧ nr (χ i) = 0) := by
    intro i; simp only [hm]
    split_ifs with h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl rfl
  have drop := drop_zero hFχ Z m hm01
  have hFm : Fam (scφ m χ) (scg m gχ) := sc_fam hFχ m
  have tot : hfEnergy Z (scφ m χ) (scg m gχ) ≤ sInf S := drop.trans (t2.trans hE)
  have om : ∀ i j, i ≠ j → ip (scφ m χ i) (scφ m χ j) = 0 := fun i j hij => by rw [ip_sc, oχ i j hij, mul_zero]
  have nm : ∀ i, m i ≠ 0 → ip (scφ m χ i) (scφ m χ i) = 1 := by
    intro i hi
    have h1 : m i = 1 := by rcases hm01 i with h | h; exacts [h, absurd h.1 hi]
    have h2 : nr (χ i) = 1 := by
      rcases nχ i with h | h
      · exfalso; apply hi; simp only [hm]; rw [if_pos h]
      · exact h
    rw [ip_nr, nr_sc, h1, h2]; simp
  by_cases hall : ∀ i, m i ≠ 0
  · refine ⟨scφ m χ, scg m gχ, (admissible_iff _ _).2 ⟨hFm, fun i j => ?_⟩, fun φ' g' h' => tot.trans (csInf_le hbd ⟨φ', g', h', rfl⟩)⟩
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; exact nm i (hall i)
    · rw [if_neg hij]; exact om i j hij
  · exfalso
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    set S0 : Finset (Fin (M + 1)) := Finset.univ.filter fun i => m i = 0 with hS0
    have hc : 0 < S0.card := Finset.card_pos.2 ⟨k, by simp [hS0, hk]⟩
    obtain ⟨n, hn⟩ : ∃ n, S0.card = n + 1 := ⟨S0.card - 1, by omega⟩
    have hbE := with_hole (M := M) (by linarith) hlow n (scφ m χ) (scg m gχ) S0 hn hFm
      (fun i hi => by
        have h0 : m i = 0 := by simpa [hS0] using hi
        refine ⟨fun x σ => ?_, fun σ α x => ?_⟩
        · unfold scφ; rw [h0]; simp
        · unfold scg; rw [h0]; simp)
      (fun i hi => nm i (by simpa [hS0] using hi)) om
    have := csInf_le hbd (show hfEnergy Z φa ga ∈ S from ⟨φa, ga, ha1, rfl⟩)
    linarith
end HE
end

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H1 := by
  intro M N Z a b hM hN hZ hab hup hlow
  subst hN
  exact HE.binding M Z a b hM hZ hab hup hlow
