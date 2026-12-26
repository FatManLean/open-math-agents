import V_F
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### radial form of the kinetic energy for `r u` -/

lemma par_cont {F : ℝ → E3 → ℝ} (h : Continuous fun p : ℝ × E3 => F p.1 p.2) : Continuous fun r => ∫ ω : sphere (0 : E3) 1, F r ω.1 ∂sg := by
  have h' : Continuous (Function.uncurry fun (r : ℝ) (ω : sphere (0 : E3) 1) => F r ω.1) := h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have := continuous_parametric_integral_of_continuous (μ := (sg : Measure (sphere (0 : E3) 1))) h' isCompact_univ
  simpa using this

lemma par_contC {F : ℝ → E3 → ℂ} (h : Continuous fun p : ℝ × E3 => F p.1 p.2) : Continuous fun r => ∫ ω : sphere (0 : E3) 1, F r ω.1 ∂sg := by
  have h' : Continuous (Function.uncurry fun (r : ℝ) (ω : sphere (0 : E3) 1) => F r ω.1) := h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have := continuous_parametric_integral_of_continuous (μ := (sg : Measure (sphere (0 : E3) 1))) h' isCompact_univ
  simpa using this

lemma uR_jc {u : E3 → ℂ} (cu : Continuous u) : Continuous fun p : ℝ × E3 => uR u p.1 p.2 := cu.comp (continuous_fst.smul continuous_snd)

/-- `r u(r x)` and its radial derivative -/
noncomputable def wR (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := (r : ℂ) * uR u r x
noncomputable def wD (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := uR u r x + (r : ℂ) * dR u r x

section
variable {u : E3 → ℂ} (cu : ContDiff ℝ 1 u)
include cu

lemma wD_jc : Continuous fun p : ℝ × E3 => wD u p.1 p.2 :=
  (uR_jc cu.continuous).add ((Complex.continuous_ofReal.comp continuous_fst).mul (dR_cont cu))

lemma wR_deriv (x : E3) (r : ℝ) : HasDerivAt (fun r => wR u r x) (wD u r x) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h2 := h1.mul (ray_deriv cu x r)
  refine h2.congr_deriv ?_
  unfold wD; ring

/-- one ray -/
lemma ray_int (x : E3) (R : ℝ) : ∫ r in (0 : ℝ)..R, ‖wD u r x‖ ^ 2 = (∫ r in (0 : ℝ)..R, r ^ 2 * ‖dR u r x‖ ^ 2) + R * ‖uR u R x‖ ^ 2 := by
  have c1 : Continuous fun r => uR u r x := (uR_jc cu.continuous).comp (Continuous.prodMk_left x)
  have c2 : Continuous fun r => dR u r x := (dR_cont cu).comp (Continuous.prodMk_left x)
  have d : ∀ r, HasDerivAt (fun r => r * ‖uR u r x‖ ^ 2) (‖uR u r x‖ ^ 2 + r * (2 * (conj (uR u r x) * dR u r x).re)) r := fun r => by
    have h := ray_deriv cu x r
    have hn : HasDerivAt (fun r => ‖uR u r x‖ ^ 2) (2 * (conj (uR u r x) * dR u r x).re) r := by
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h
      have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h
      have e : (fun r => ‖uR u r x‖ ^ 2) = fun r => (uR u r x).re ^ 2 + (uR u r x).im ^ 2 := by
        funext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [e]
      refine ((hr.pow 2).add (hi.pow 2)).congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      push_cast; ring
    refine ((hasDerivAt_id r).mul hn).congr_deriv ?_
    simp
  have cd : Continuous fun r => ‖uR u r x‖ ^ 2 + r * (2 * (conj (uR u r x) * dR u r x).re) :=
    (c1.norm.pow 2).add (continuous_id.mul (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp c1).mul c2))))
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (fun r _ => d r) (cd.intervalIntegrable _ _)
  have e : ∀ r, ‖wD u r x‖ ^ 2 = r ^ 2 * ‖dR u r x‖ ^ 2 + (‖uR u r x‖ ^ 2 + r * (2 * (conj (uR u r x) * dR u r x).re)) := fun r => by
    unfold wD
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add ((continuous_id.pow 2).mul (c2.norm.pow 2) |>.intervalIntegrable _ _) (cd.intervalIntegrable _ _), f]
  simp

/-- swapping the ray integral and the sphere integral -/
lemma swap_int {F : ℝ → E3 → ℝ} (h : Continuous fun p : ℝ × E3 => F p.1 p.2) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0 : ℝ)..R, ∫ ω : sphere (0 : E3) 1, F r ω.1 ∂sg = ∫ ω : sphere (0 : E3) 1, ∫ r in (0 : ℝ)..R, F r ω.1 ∂sg := by
  have h' : Continuous (Function.uncurry fun (r : ℝ) (ω : sphere (0 : E3) 1) => F r ω.1) := h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  simp only [intervalIntegral.integral_of_le hR]
  refine integral_integral_swap ?_
  have ic : IntegrableOn (Function.uncurry fun (r : ℝ) (ω : sphere (0 : E3) 1) => F r ω.1) (Icc 0 R ×ˢ univ) (volume.prod sg) :=
    h'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have : ((volume.restrict (Ioc (0 : ℝ) R)).prod sg) = (volume.prod sg).restrict (Ioc 0 R ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  exact ic.mono_set (Set.prod_mono Ioc_subset_Icc_self le_rfl)

/-- **kinetic energy of `r u` in a ball** -/
theorem kin_ball {R : ℝ} (hR : 0 < R) : ∫ r in (0 : ℝ)..R, (nq (wD u r) + ad (uR u r)) =
    (∫ x in closedBall (0 : E3) R, ∑ α, ‖pd u α x‖ ^ 2) + R * nq (uR u R) := by
  have cw : Continuous fun r => nq (wD u r) := par_cont (F := fun r x => ‖wD u r x‖ ^ 2) ((wD_jc cu).norm.pow 2)
  have cd : Continuous fun r => nq (dR u r) := par_cont (F := fun r x => ‖dR u r x‖ ^ 2) ((dR_cont cu).norm.pow 2)
  have cLa : ∀ p, Continuous fun q : ℝ × E3 => La p (uR u q.1) q.2 := fun p => by
    unfold La Lo
    simp only [pd_uR cu]
    have cx : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => ((q.2 i : ℝ) : ℂ) := fun i =>
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
    have cp : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (q.1 : ℂ) * pd u i (q.1 • q.2) := fun i =>
      (Complex.continuous_ofReal.comp continuous_fst).mul ((pd_cont cu i).comp (continuous_fst.smul continuous_snd))
    exact ((cx _).mul (cp _)).sub ((cx _).mul (cp _))
  have ca : Continuous fun r => ad (uR u r) := par_cont (F := fun r x => ∑ p, ‖La p (uR u r) x‖ ^ 2) (continuous_finsetSum _ fun p _ => (cLa p).norm.pow 2)
  have e1 : ∫ r in (0 : ℝ)..R, nq (wD u r) = (∫ r in (0 : ℝ)..R, r ^ 2 * nq (dR u r)) + R * nq (uR u R) := by
    have a1 : ∫ r in (0 : ℝ)..R, nq (wD u r) = ∫ ω : sphere (0 : E3) 1, ∫ r in (0 : ℝ)..R, ‖wD u r ω.1‖ ^ 2 ∂sg :=
      swap_int cu (F := fun r x => ‖wD u r x‖ ^ 2) ((wD_jc cu).norm.pow 2) hR.le
    have c2 : Continuous fun p : ℝ × E3 => p.1 ^ 2 * ‖dR u p.1 p.2‖ ^ 2 := (continuous_fst.pow 2).mul ((dR_cont cu).norm.pow 2)
    have a2 : ∫ r in (0 : ℝ)..R, r ^ 2 * nq (dR u r) = ∫ ω : sphere (0 : E3) 1, ∫ r in (0 : ℝ)..R, r ^ 2 * ‖dR u r ω.1‖ ^ 2 ∂sg := by
      rw [← swap_int cu (F := fun r x => r ^ 2 * ‖dR u r x‖ ^ 2) c2 hR.le]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only; unfold nq; rw [integral_const_mul]
    rw [a1, a2]
    simp only [ray_int cu]
    have i1 : Integrable (fun ω : sphere (0 : E3) 1 => ∫ r in (0 : ℝ)..R, r ^ 2 * ‖dR u r ω.1‖ ^ 2) sg := by
      have : Continuous fun ω : sphere (0 : E3) 1 => ∫ r in (0 : ℝ)..R, r ^ 2 * ‖dR u r ω.1‖ ^ 2 :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (c2.comp ((continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))) 0 R
      exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun ω : sphere (0 : E3) 1 => R * ‖uR u R ω.1‖ ^ 2) sg := (sg_int' (((uR_c1 cu R).continuous).norm.pow 2)).const_mul R
    rw [integral_add i1 i2, integral_const_mul]; rfl
  have e2 : ∫ x in closedBall (0 : E3) R, ∑ α, ‖pd u α x‖ ^ 2 = ∫ r in (0 : ℝ)..R, (r ^ 2 * nq (dR u r) + ad (uR u r)) := by
    have cS : Continuous fun x => ∑ α, ‖pd u α x‖ ^ 2 := continuous_finsetSum _ fun α _ => (pd_cont cu α).norm.pow 2
    let a : ℝ → ℝ := (Iic R).indicator 1
    have ea : ∀ x : E3, a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 = (closedBall (0 : E3) R).indicator (fun x => ∑ α, ‖pd u α x‖ ^ 2) x := fun x => by
      by_cases hx : ‖x‖ ≤ R
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
        simp only [a]; rw [indicator_of_mem (show ‖x‖ ∈ Iic R from hx), Pi.one_apply, one_mul]
      · rw [indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.1 h)]
        simp only [a]; rw [indicator_of_notMem (show ‖x‖ ∉ Iic R from hx), zero_mul]
    have ia : Integrable fun x : E3 => a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 := by
      simp only [ea]
      exact (integrable_indicator_iff measurableSet_closedBall).2 (cS.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
    have k := (kin_polar cu ia).2
    simp only [ea] at k
    rw [integral_indicator measurableSet_closedBall] at k
    rw [k, intervalIntegral.integral_of_le hR.le]
    have : ∀ r, a r * (r ^ 2 * nq (dR u r) + ad (uR u r)) = (Iic R).indicator (fun r => r ^ 2 * nq (dR u r) + ad (uR u r)) r := fun r => by
      simp only [a]
      by_cases hr : r ∈ Iic R
      · rw [indicator_of_mem hr, indicator_of_mem hr, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]
    simp only [this]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have i1 : IntervalIntegrable (fun r => r ^ 2 * nq (dR u r)) volume 0 R := ((continuous_id.pow 2).mul cd).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => ad (uR u r)) volume 0 R := ca.intervalIntegrable _ _
  rw [e2, intervalIntegral.integral_add (cw.intervalIntegrable _ _) i3, intervalIntegral.integral_add i1 i3, e1]; ring
end

end HR

#print axioms HR.kin_ball
