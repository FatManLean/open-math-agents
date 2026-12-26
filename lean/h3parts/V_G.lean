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

/-- `r u(r x)` and `r` times the radial derivative of `u` -/
noncomputable def wR (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := (r : ℂ) * uR u r x
noncomputable def pD (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := (r : ℂ) * dR u r x

lemma nq_pD (u : E3 → ℂ) (r : ℝ) : nq (pD u r) = r ^ 2 * nq (dR u r) := by
  unfold nq pD
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])

section
variable {u : E3 → ℂ} (cu : ContDiff ℝ 1 u)
include cu

lemma pD_jc : Continuous fun p : ℝ × E3 => pD u p.1 p.2 := (Complex.continuous_ofReal.comp continuous_fst).mul (dR_cont cu)

lemma La_jc (p : Fin 3) : Continuous fun q : ℝ × E3 => La p (uR u q.1) q.2 := by
  unfold La Lo
  simp only [pd_uR cu]
  have cx : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => ((q.2 i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
  have cp : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (q.1 : ℂ) * pd u i (q.1 • q.2) := fun i =>
    (Complex.continuous_ofReal.comp continuous_fst).mul ((pd_cont cu i).comp (continuous_fst.smul continuous_snd))
  exact ((cx _).mul (cp _)).sub ((cx _).mul (cp _))

lemma kd_cont : Continuous fun r => nq (pD u r) + ad (uR u r) :=
  (par_cont (F := fun r x => ‖pD u r x‖ ^ 2) ((pD_jc cu).norm.pow 2)).add
    (par_cont (F := fun r x => ∑ p, ‖La p (uR u r) x‖ ^ 2) (continuous_finsetSum _ fun p _ => (La_jc cu p).norm.pow 2))

/-- **kinetic energy in a ball**, with a radial weight -/
theorem kin_ball {a : ℝ → ℝ} (ca : Continuous a) {R : ℝ} (hR : 0 < R) : ∫ x in closedBall (0 : E3) R, a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 =
    ∫ r in (0 : ℝ)..R, a r * (nq (pD u r) + ad (uR u r)) := by
  have cS : Continuous fun x => a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 := (ca.comp continuous_norm).mul (continuous_finsetSum _ fun α _ => (pd_cont cu α).norm.pow 2)
  let b : ℝ → ℝ := (Iic R).indicator a
  have ea : ∀ x : E3, b ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 = (closedBall (0 : E3) R).indicator (fun x => a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2) x := fun x => by
    by_cases hx : ‖x‖ ≤ R
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
      simp only [b]; rw [indicator_of_mem (show ‖x‖ ∈ Iic R from hx)]
    · rw [indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.1 h)]
      simp only [b]; rw [indicator_of_notMem (show ‖x‖ ∉ Iic R from hx), zero_mul]
  have ia : Integrable fun x : E3 => b ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 := by
    simp only [ea]
    exact (integrable_indicator_iff measurableSet_closedBall).2 (cS.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
  have k := (kin_polar cu ia).2
  simp only [ea] at k
  rw [integral_indicator measurableSet_closedBall] at k
  rw [k, intervalIntegral.integral_of_le hR.le]
  have : ∀ r, b r * (r ^ 2 * nq (dR u r) + ad (uR u r)) = (Iic R).indicator (fun r => a r * (nq (pD u r) + ad (uR u r))) r := fun r => by
    simp only [b]
    by_cases hr : r ∈ Iic R
    · rw [indicator_of_mem hr, indicator_of_mem hr, nq_pD]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]
  simp only [this]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
end

end HR

#print axioms HR.kin_ball
