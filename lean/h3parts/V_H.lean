import V_G
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e sq_int hardy)

/-! ### all terms of the energy in radial form -/

lemma nq_wR (u : E3 → ℂ) (r : ℝ) : nq (wR u r) = r ^ 2 * nq (uR u r) := by
  unfold nq wR
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])

/-- an integral over space becomes an integral over radii -/
lemma polar_nn {F : E3 → ℝ} (iF : Integrable F) {R : ℝ} (hR : 0 ≤ R) (z : ∀ x, R < ‖x‖ → F x = 0) :
    IntervalIntegrable (fun r => r ^ 2 * ∫ ω : sphere (0 : E3) 1, F (r • ω.1) ∂sg) volume 0 R ∧ ∫ x, F x = ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ ω : sphere (0 : E3) 1, F (r • ω.1) ∂sg := by
  obtain ⟨h1, h2⟩ := polarR iF
  have zz : ∀ r ∈ Ioi R, r ^ 2 * ∫ ω : sphere (0 : E3) 1, F (r • ω.1) ∂sg = 0 := fun r hr => by
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have : ∀ ω : sphere (0 : E3) 1, F (r • ω.1) = 0 := fun ω => z _ (by
      rw [norm_smul, sph_norm ω, mul_one, Real.norm_eq_abs, abs_of_pos r0]; exact hr)
    simp only [this, integral_zero, mul_zero]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (h1.mono_set Ioc_subset_Ioi_self), ?_⟩
  rw [h2, intervalIntegral.integral_of_le hR, ← Ioc_union_Ioi_eq_Ioi hR, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (h1.mono_set Ioc_subset_Ioi_self)
    (h1.mono_set (Ioi_subset_Ioi hR)), setIntegral_congr_fun measurableSet_Ioi zz]
  simp

section
variable {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R ≤ ‖x‖ → u x = 0)
include cu hR zu

lemma zsupp : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
  rw [mem_closedBall_zero_iff]; by_contra h; exact hx (zu x (le_of_lt (not_le.1 h)))

lemma zpd {x : E3} (hx : R < ‖x‖) (α : Fin 3) : pd u α x = 0 := by
  have : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    exact zu z (le_of_lt hz)
  unfold pd; rw [this.fderiv_eq]; simp

/-- kinetic energy -/
theorem kin_rad : ∫ x, ∑ α, ‖pd u α x‖ ^ 2 = ∫ r in (0 : ℝ)..R, (nq (wD u r) + ad (uR u r)) := by
  rw [kin_ball cu hR]
  have e1 : nq (uR u R) = 0 := by
    unfold nq uR
    have : ∀ ω : sphere (0 : E3) 1, u (R • ω.1) = 0 := fun ω => zu _ (by rw [norm_smul, sph_norm ω, mul_one, Real.norm_eq_abs, abs_of_pos hR])
    simp [this]
  rw [e1, mul_zero, add_zero, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall (0 : E3) R
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have : R < ‖x‖ := by rw [mem_closedBall_zero_iff] at hx; exact not_le.1 hx
    exact Finset.sum_eq_zero fun α _ => by rw [zpd cu hR zu this]; simp

/-- potential energy of a function that is zonal on every sphere -/
theorem pot_rad {G : E3 → ℝ} {g : ℝ → ℝ → ℝ} (iG : Integrable fun x => G x * ‖u x‖ ^ 2) (hG : ∀ r, 0 < r → ∀ ω : sphere (0 : E3) 1, G (r • ω.1) = g r (ω.1 2)) :
    IntervalIntegrable (fun r => nw (g r) (wR u r)) volume 0 R ∧ ∫ x, G x * ‖u x‖ ^ 2 = ∫ r in (0 : ℝ)..R, nw (g r) (wR u r) := by
  obtain ⟨h1, h2⟩ := polar_nn iG hR.le fun x hx => by rw [zu x (le_of_lt hx)]; simp
  have e : ∀ r ∈ Ioc (0 : ℝ) R, r ^ 2 * ∫ ω : sphere (0 : E3) 1, G (r • ω.1) * ‖u (r • ω.1)‖ ^ 2 ∂sg = nw (g r) (wR u r) := fun r hr => by
    unfold nw wR uR
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hG r hr.1 ω, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at h1 ⊢
    exact (integrableOn_congr_fun e measurableSet_Ioc).1 h1
  · rw [h2, intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
    exact setIntegral_congr_fun measurableSet_Ioc e
end

/-- pairing of two functions in radial form -/
theorem pair_rad {g Φ : E3 → ℂ} (cg : Continuous g) (cΦ : Continuous Φ) {R : ℝ} (hR : 0 < R) (zg : ∀ x, R ≤ ‖x‖ → g x = 0) :
    IntervalIntegrable (fun r => (ip (wR g r) (wR Φ r)).re) volume 0 R ∧ (∫ x, conj (g x) * Φ x).re = ∫ r in (0 : ℝ)..R, (ip (wR g r) (wR Φ r)).re := by
  have sg' : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra h; exact hx (zg x (le_of_lt (not_le.1 h)))
  have cp : Continuous fun x => conj (g x) * Φ x := (Complex.continuous_conj.comp cg).mul cΦ
  have ii : Integrable fun x => conj (g x) * Φ x := cp.integrable_of_hasCompactSupport (sg'.comp_left (g := conj) (map_zero _)).mul_right
  have re : (∫ x, conj (g x) * Φ x).re = ∫ x, (conj (g x) * Φ x).re := (integral_re ii).symm
  obtain ⟨h1, h2⟩ := polar_nn ii.re hR.le fun x hx => by simp [zg x (le_of_lt hx)]
  have e : ∀ r : ℝ, r ^ 2 * ∫ ω : sphere (0 : E3) 1, RCLike.re (conj (g (r • ω.1)) * Φ (r • ω.1)) ∂sg = (ip (wR g r) (wR Φ r)).re := fun r => by
    have c1 : Continuous (wR g r) := continuous_const.mul (cg.comp (continuous_const_smul r))
    have c2 : Continuous (wR Φ r) := continuous_const.mul (cΦ.comp (continuous_const_smul r))
    have : (ip (wR g r) (wR Φ r)).re = ∫ ω : sphere (0 : E3) 1, (conj (wR g r ω.1) * wR Φ r ω.1).re ∂sg := (integral_re (ip_int c1 c2)).symm
    rw [this, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [wR, uR, map_mul, Complex.conj_ofReal, RCLike.re_to_complex]
    have : (r : ℂ) * conj (g (r • ω.1)) * ((r : ℂ) * Φ (r • ω.1)) = ((r ^ 2 : ℝ) : ℂ) * (conj (g (r • ω.1)) * Φ (r • ω.1)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  simp only [e] at h1 h2
  exact ⟨h1, by rw [re]; exact h2⟩

/-- **Coulomb energy through its potential, in radial form** -/
theorem coul_rad {g : E3 → ℂ} (cg : ContDiff ℝ 1 g) {R0 : ℝ} (hR0 : 0 < R0) (zg : ∀ x, R0 ≤ ‖x‖ → g x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N ≥ N0, R0 ≤ (N : ℝ) + 1 ∧ (∫ r in (0 : ℝ)..((N : ℝ) + 1), (1 / (4 * Real.pi) * (nq (wD (Ph g) r) + ad (uR (Ph g) r)) - 2 * (ip (wR g r) (wR (Ph g) r)).re)) - ε ≤
      -(∫ x, conj (Ph g x) * g x).re := by
  have sg' := zsupp cg hR0 zg
  have cP := Ph_c1 cg sg'
  obtain ⟨C, n, C0, dec⟩ := Ph_decay cg sg'
  have pp := Real.pi_pos
  obtain ⟨N1, hN1⟩ := en_le cg sg' (ε := 2 * Real.pi * ε) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (max R0 (2 * C ^ 2 / ε))
  refine ⟨max N1 (max N2 n), fun N hN => ?_⟩
  have a1 : N1 ≤ N := (le_max_left _ _).trans hN
  have a2 : (N2 : ℝ) ≤ N := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have a3 : (n : ℝ) ≤ N := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  set R : ℝ := (N : ℝ) + 1 with hR
  have R0' : R0 ≤ R := by linarith [le_max_left R0 (2 * C ^ 2 / ε)]
  have Rp : 0 < R := by positivity
  have zg' : ∀ x, R ≤ ‖x‖ → g x = 0 := fun x hx => zg x (R0'.trans hx)
  have k := kin_ball cP Rp
  have en := hN1 N a1
  obtain ⟨p1, p2⟩ := pair_rad cg.continuous cP.continuous Rp zg'
  have sym : (∫ x, conj (g x) * Ph g x).re = (∫ x, conj (Ph g x) * g x).re := by
    have : ∫ x, conj (g x) * Ph g x = conj (∫ x, conj (Ph g x) * g x) := by
      rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_conj]; ring)
    rw [this, Complex.conj_re]
  -- the boundary term
  have bd : R * nq (uR (Ph g) R) ≤ 2 * Real.pi * ε := by
    have : nq (uR (Ph g) R) ≤ 4 * Real.pi * (C * R⁻¹) ^ 2 := by
      have i1 : Integrable (fun ω : sphere (0 : E3) 1 => ‖uR (Ph g) R ω.1‖ ^ 2) sg := sg_int' (((uR_c1 cP R).continuous).norm.pow 2)
      have h := integral_mono i1 (sg_const ((C * R⁻¹) ^ 2)) fun ω => by
        have nr : ‖R • ω.1‖ = R := by rw [norm_smul, sph_norm ω, mul_one, Real.norm_eq_abs, abs_of_pos Rp]
        have := (dec (R • ω.1) (by rw [nr]; linarith)).1
        rw [nr] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      rw [integral_const, sg_univ, smul_eq_mul] at h
      exact h
    have e : R * (4 * Real.pi * (C * R⁻¹) ^ 2) = 4 * Real.pi * (C ^ 2 / R) := by field_simp
    have f : C ^ 2 / R ≤ ε / 2 := by
      rw [div_le_iff₀ Rp]
      have h1 : 2 * C ^ 2 / ε ≤ R := by linarith [le_max_right R0 (2 * C ^ 2 / ε)]
      rw [div_le_iff₀ hε] at h1; linarith
    calc R * nq (uR (Ph g) R) ≤ R * (4 * Real.pi * (C * R⁻¹) ^ 2) := mul_le_mul_of_nonneg_left this Rp.le
      _ = 4 * Real.pi * (C ^ 2 / R) := e
      _ ≤ 4 * Real.pi * (ε / 2) := mul_le_mul_of_nonneg_left f (by positivity)
      _ = 2 * Real.pi * ε := by ring
  refine ⟨R0', ?_⟩
  have cw : Continuous fun r => nq (wD (Ph g) r) := par_cont (F := fun r x => ‖wD (Ph g) r x‖ ^ 2) ((wD_jc cP).norm.pow 2)
  have cLa : ∀ p, Continuous fun q : ℝ × E3 => La p (uR (Ph g) q.1) q.2 := fun p => by
    unfold La Lo
    simp only [pd_uR cP]
    have cx : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => ((q.2 i : ℝ) : ℂ) := fun i =>
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
    have cp : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (q.1 : ℂ) * pd (Ph g) i (q.1 • q.2) := fun i =>
      (Complex.continuous_ofReal.comp continuous_fst).mul ((pd_cont cP i).comp (continuous_fst.smul continuous_snd))
    exact ((cx _).mul (cp _)).sub ((cx _).mul (cp _))
  have ca : Continuous fun r => ad (uR (Ph g) r) := par_cont (F := fun r x => ∑ p, ‖La p (uR (Ph g) r) x‖ ^ 2) (continuous_finsetSum _ fun p _ => (cLa p).norm.pow 2)
  rw [intervalIntegral.integral_sub (((cw.add ca).const_mul _).intervalIntegrable _ _) (p1.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, k, ← p2, sym]
  have q : 1 / (4 * Real.pi) * ((∫ x in closedBall (0 : E3) R, ∑ α, ‖pd (Ph g) α x‖ ^ 2) + R * nq (uR (Ph g) R)) ≤ (∫ x, conj (Ph g x) * g x).re + ε := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  linarith

end HR

#print axioms HR.kin_rad
#print axioms HR.pot_rad
#print axioms HR.coul_rad
