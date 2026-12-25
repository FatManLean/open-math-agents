import Z_G
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-- restriction of `u` to the sphere of radius `r`, as a function of the direction -/
def uR (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := u (r • x)
/-- radial derivative on the sphere of radius `r` -/
noncomputable def dR (u : E3 → ℂ) (r : ℝ) (x : E3) : ℂ := ∑ α, (x α : ℂ) * pd u α (r • x)

section
variable {u : E3 → ℂ}

lemma uR_c1 (cu : ContDiff ℝ 1 u) (r : ℝ) : ContDiff ℝ 1 (uR u r) := cu.comp (contDiff_const_smul r)

lemma pd_cont (cu : ContDiff ℝ 1 u) (α : Fin 3) : Continuous (pd u α) := (cu.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma pd_uR (cu : ContDiff ℝ 1 u) (r : ℝ) (α : Fin 3) (x : E3) : pd (uR u r) α x = r * pd u α (r • x) := by
  have h1 : HasFDerivAt (fun x : E3 => r • x) (r • ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).const_smul r
  have h2 := (cu.differentiable one_ne_zero (r • x)).hasFDerivAt.comp x h1
  have h3 : fderiv ℝ (uR u r) x = (fderiv ℝ u (r • x)).comp (r • ContinuousLinearMap.id ℝ E3) := h2.fderiv
  unfold pd
  rw [h3]
  simp

lemma uR_supp (su : HasCompactSupport u) {r : ℝ} (hr : 0 < r) : HasCompactSupport (uR u r) :=
  su.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')

lemma dR_cont (cu : ContDiff ℝ 1 u) : Continuous fun p : ℝ × E3 => dR u p.1 p.2 := by
  unfold dR
  refine continuous_finsetSum _ fun α _ => ?_
  exact (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp continuous_snd)).mul
    ((pd_cont cu α).comp (continuous_fst.smul continuous_snd))

lemma pd_bdd (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) : ∃ B, 0 ≤ B ∧ ∀ α x, ‖pd u α x‖ ≤ B := by
  have h := (su.fderiv ℝ).exists_bound_of_continuous (cu.continuous_fderiv one_ne_zero)
  obtain ⟨B, hB⟩ := h
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun α x => ?_⟩
  unfold pd
  refine ((fderiv ℝ u x).le_opNorm _).trans ?_
  have : ‖e α‖ = 1 := by simp [e]
  rw [this, mul_one]; exact hB x

lemma dR_bdd {B : ℝ} (hB : ∀ α x, ‖pd u α x‖ ≤ B) (r : ℝ) (ω : sphere (0 : E3) 1) : ‖dR u r ω.1‖ ≤ 3 * B := by
  unfold dR
  refine (norm_sum_le _ _).trans ?_
  have : ∀ α ∈ (Finset.univ : Finset (Fin 3)), ‖((ω.1 α : ℝ) : ℂ) * pd u α (r • ω.1)‖ ≤ B := fun α _ => by
    rw [norm_mul]
    exact (mul_le_mul (co_le ω α) (hB α _) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp

/-- derivative along the ray -/
lemma ray_deriv (cu : ContDiff ℝ 1 u) (x : E3) (r : ℝ) : HasDerivAt (fun r => uR u r x) (dR u r x) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • x) x r := by simpa using (hasDerivAt_id r).smul_const x
  have h2 := (cu.differentiable one_ne_zero (r • x)).hasFDerivAt.comp_hasDerivAt r h1
  have h3 : fderiv ℝ u (r • x) x = dR u r x := by
    unfold dR pd
    have hx : x = ∑ α, x α • e α := by
      ext i; simp [e, Finset.sum_apply, Pi.single_apply]
    have h4 : fderiv ℝ u (r • x) x = fderiv ℝ u (r • x) (∑ α, x α • e α) := congrArg _ hx
    rw [h4, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul, Complex.real_smul]
  rw [h3] at h2
  exact h2

/-- the projections on fixed angular functions are differentiable in the radius -/
lemma ip_deriv (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) {Y : E3 → ℂ} (cY : Continuous Y) (r : ℝ) :
    HasDerivAt (fun r => ip Y (uR u r)) (ip Y (dR u r)) r := by
  obtain ⟨B, hB0, hB⟩ := pd_bdd cu su
  have c1 : ∀ r, Continuous (uR u r) := fun r => (uR_c1 cu r).continuous
  have c2 : ∀ r, Continuous (dR u r) := fun r => (dR_cont cu).comp (Continuous.prodMk_right r)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sg) (F := fun r (ω : sphere (0 : E3) 1) => conj (Y ω.1) * uR u r ω.1)
    (F' := fun r (ω : sphere (0 : E3) 1) => conj (Y ω.1) * dR u r ω.1) (x₀ := r) (s := univ) (bound := fun ω => ‖Y ω.1‖ * (3 * B)) univ_mem
    (Eventually.of_forall fun r => (ip_int cY (c1 r)).1) (ip_int cY (c1 r)) (ip_int cY (c2 r)).1
    (Eventually.of_forall fun ω r _ => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (dR_bdd hB r ω) (norm_nonneg _))
    ((sg_int' cY.norm).mul_const _) (Eventually.of_forall fun ω r _ => (ray_deriv cu ω.1 r).const_mul _)
  exact h.2

/-- the gradient in polar coordinates -/
lemma grad_polar (cu : ContDiff ℝ 1 u) (r : ℝ) (ω : sphere (0 : E3) 1) :
    r ^ 2 * ∑ α, ‖pd u α (r • ω.1)‖ ^ 2 = r ^ 2 * ‖dR u r ω.1‖ ^ 2 + ∑ p, ‖La p (uR u r) ω.1‖ ^ 2 := by
  have h := grad_split (uR u r) (sph_norm ω)
  simp only [pd_uR cu] at h
  have e1 : ∑ α, ‖(r : ℂ) * pd u α (r • ω.1)‖ ^ 2 = r ^ 2 * ∑ α, ‖pd u α (r • ω.1)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∑ α, ((ω.1 α : ℝ) : ℂ) * ((r : ℂ) * pd u α (r • ω.1)) = (r : ℂ) * dR u r ω.1 := by
    unfold dR
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [e1, e2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- polar coordinates for real functions -/
lemma polarR {F : E3 → ℝ} (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => r ^ 2 * ∫ ω, F (r • ω.1) ∂sg) (Ioi 0) ∧ ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ ω, F (r • ω.1) ∂sg := by
  obtain ⟨h1, h2⟩ := polar (F := fun x => (F x : ℂ)) hF.ofReal
  have e1 : ∀ r : ℝ, (r : ℂ) ^ 2 * ∫ ω, (F (r • ω.1) : ℂ) ∂sg = ((r ^ 2 * ∫ ω, F (r • ω.1) ∂sg : ℝ) : ℂ) := fun r => by
    rw [integral_complex_ofReal]; push_cast; ring
  simp only [e1] at h1 h2
  have h3 : IntegrableOn (fun r : ℝ => (((r ^ 2 * ∫ ω, F (r • ω.1) ∂sg : ℝ) : ℂ)).re) (Ioi 0) := h1.re
  refine ⟨h3, ?_⟩
  rw [integral_complex_ofReal, integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- **kinetic energy with a radial weight, in polar coordinates** -/
lemma kin_polar (cu : ContDiff ℝ 1 u) {a : ℝ → ℝ} (ia : Integrable fun x : E3 => a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2) :
    IntegrableOn (fun r : ℝ => a r * (r ^ 2 * nq (dR u r) + ad (uR u r))) (Ioi 0) ∧
      ∫ x, a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 = ∫ r in Ioi (0 : ℝ), a r * (r ^ 2 * nq (dR u r) + ad (uR u r)) := by
  obtain ⟨h1, h2⟩ := polarR ia
  have e1 : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * ∫ ω, a ‖r • ω.1‖ * ∑ α, ‖pd u α (r • ω.1)‖ ^ 2 ∂sg = a r * (r ^ 2 * nq (dR u r) + ad (uR u r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have c2 : Continuous (dR u r) := (dR_cont cu).comp (Continuous.prodMk_right r)
    have n1 : ∀ ω : sphere (0 : E3) 1, ‖r • ω.1‖ = r := fun ω => by rw [norm_smul, sph_norm ω, mul_one, Real.norm_of_nonneg hr0.le]
    simp only [n1]
    rw [integral_const_mul]
    have : r ^ 2 * ∫ ω, ∑ α, ‖pd u α (r • ω.1)‖ ^ 2 ∂sg = r ^ 2 * nq (dR u r) + ad (uR u r) := by
      rw [← integral_const_mul]
      simp only [grad_polar cu]
      unfold nq ad
      have i1 : Integrable (fun ω : sphere (0 : E3) 1 => r ^ 2 * ‖dR u r ω.1‖ ^ 2) sg := (sg_int' (c2.norm.pow 2)).const_mul _
      have i2 : Integrable (fun ω : sphere (0 : E3) 1 => ∑ p, ‖La p (uR u r) ω.1‖ ^ 2) sg :=
        integrable_finsetSum _ fun p _ => sg_int' ((La_cont p (uR_c1 cu r)).norm.pow 2)
      rw [integral_add i1 i2, integral_const_mul]
    linear_combination a r * this
  exact ⟨h1.congr_fun e1 measurableSet_Ioi, by rw [h2]; exact setIntegral_congr_fun measurableSet_Ioi e1⟩

lemma pot_polar {w : ℝ → ℝ} (iw : Integrable fun x : E3 => w ‖x‖ * ‖u x‖ ^ 2) :
    IntegrableOn (fun r : ℝ => r ^ 2 * (w r * nq (uR u r))) (Ioi 0) ∧
      ∫ x, w ‖x‖ * ‖u x‖ ^ 2 = ∫ r in Ioi (0 : ℝ), r ^ 2 * (w r * nq (uR u r)) := by
  obtain ⟨h1, h2⟩ := polarR iw
  have e1 : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * ∫ ω, w ‖r • ω.1‖ * ‖u (r • ω.1)‖ ^ 2 ∂sg = r ^ 2 * (w r * nq (uR u r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have n1 : ∀ ω : sphere (0 : E3) 1, ‖r • ω.1‖ = r := fun ω => by rw [norm_smul, sph_norm ω, mul_one, Real.norm_of_nonneg hr0.le]
    simp only [n1]
    rw [integral_const_mul]; rfl
  exact ⟨h1.congr_fun e1 measurableSet_Ioi, by rw [h2]; exact setIntegral_congr_fun measurableSet_Ioi e1⟩

/-- Bessel's inequality on the sphere -/
lemma bessel_sph {L : ℕ} {J : Type} [Fintype J] [DecidableEq J] {Y : J → E3 → ℂ} {la : J → ℝ} (H : Harm L Y la) {f : E3 → ℂ} (cf : Continuous f) :
    ∑ j, ‖ip (Y j) f‖ ^ 2 ≤ nq f := by
  have cY := fun j => (vn_cont (H.mem j)).continuous
  set g : E3 → ℂ := ∑ j, ip (Y j) f • Y j with hg
  have csm : ∀ j : J, Continuous (ip (Y j) f • Y j) := fun j => continuous_const.smul (cY j)
  have mg : g ∈ Vn L := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H.mem j)
  have cg : Continuous g := (vn_cont mg).continuous
  have ig : ∀ h : E3 → ℂ, Continuous h → ip h g = ∑ j, ip (Y j) f * ip h (Y j) := fun h ch => by
    rw [hg, ip_sum_r _ ch csm]; simp only [ip_smul_r]
  have e1 : ip g f = ((∑ j, ‖ip (Y j) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ip_conj f g, ig f cf, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ip f (Y j) = conj (ip (Y j) f) := (ip_conj _ _).symm
    rw [h, map_mul, Complex.conj_conj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have e2 : ip g g = ((∑ j, ‖ip (Y j) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [ig g cg]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ip g (Y j) = conj (ip (Y j) f) := by
      rw [← ip_conj (Y j) g, ig (Y j) (cY j)]
      simp [H.on]
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have e3 : ip (f - g) (f - g) = ((nq f - ∑ j, ‖ip (Y j) f‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ip (f - g) (f - g) = ip f f - ip f g - (ip g f - ip g g) := by
      have hc : ∀ h : E3 → ℂ, Continuous h → ip (f - g) h = ip f h - ip g h := fun h ch => by
        rw [← ip_conj h (f - g), ip_sub_r ch cf cg, map_sub, ip_conj, ip_conj]
      rw [ip_sub_r (cf.sub cg) cf cg, hc f cf, hc g cg]; ring
    have h2 : ip f g = conj (ip g f) := (ip_conj g f).symm
    rw [h1, h2, e1, e2, ip_self, Complex.conj_ofReal]; push_cast; ring
  have h := nq_nn (f - g)
  rw [ip_self] at e3
  have := Complex.ofReal_injective e3
  linarith
end
end HR
#print axioms HR.kin_polar
#print axioms HR.ip_deriv
#print axioms HR.bessel_sph
