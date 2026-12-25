import Z_A
open MeasureTheory Set Filter Topology Finset Metric
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR

/-- surface measure of the unit sphere -/
noncomputable abbrev sg : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

lemma polar_mp : MeasurePreserving (homeomorphUnitSphereProd E3) ((volume : Measure E3).comap ((↑) : ({0}ᶜ : Set E3) → E3))
    (sg.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at h
  exact h

lemma polar_prod (F : E3 → ℂ) :
    (Integrable F ↔ Integrable (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1)) (sg.prod (Measure.volumeIoiPow 2))) ∧
      ∫ x, F x = ∫ p : sphere (0 : E3) 1 × Ioi (0 : ℝ), F (p.2.1 • p.1.1) ∂(sg.prod (Measure.volumeIoiPow 2)) := by
  have h := polar_mp
  have me := (homeomorphUnitSphereProd E3).measurableEmbedding
  have e : ∀ x : ({0}ᶜ : Set E3), F (((homeomorphUnitSphereProd E3) x).2.1 • ((homeomorphUnitSphereProd E3) x).1.1) = F x := fun x => by
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  have hs : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton _).compl
  constructor
  · rw [← h.integrable_comp_emb me]
    have e1 : ((fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1)) ∘ homeomorphUnitSphereProd E3) = F ∘ ((↑) : ({0}ᶜ : Set E3) → E3) :=
      funext e
    rw [e1, ← integrableOn_iff_comap_subtypeVal hs, IntegrableOn, restrict_compl_singleton]
  · rw [← h.integral_comp me]
    simp only [e]
    rw [integral_subtype_comap hs, restrict_compl_singleton]

lemma ipow (φ : ℝ → ℂ) :
    (Integrable (fun q : Ioi (0 : ℝ) => φ q.1) (Measure.volumeIoiPow 2) ↔ IntegrableOn (fun r : ℝ => (r : ℂ) ^ 2 * φ r) (Ioi 0)) ∧
      ∫ q : Ioi (0 : ℝ), φ q.1 ∂(Measure.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * φ r := by
  have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2) := by fun_prop
  have e : ∀ r : Ioi (0 : ℝ), (ENNReal.ofReal (r.1 ^ 2)).toReal • φ r.1 = (r.1 : ℂ) ^ 2 * φ r.1 := fun r => by
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow]
  constructor
  · rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [e]
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    rfl
  · rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [e]
    exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r : ℂ) ^ 2 * φ r)

/-- **polar coordinates** -/
theorem polar {F : E3 → ℂ} (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ 2 * ∫ ω, F (r • ω.1) ∂sg) (Ioi 0) ∧
      ∫ x, F x = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * ∫ ω, F (r • ω.1) ∂sg := by
  obtain ⟨h1, h2⟩ := polar_prod F
  have h := h1.1 hF
  obtain ⟨k1, k2⟩ := ipow fun r => ∫ ω, F (r • ω.1) ∂sg
  refine ⟨k1.1 h.integral_prod_right, ?_⟩
  rw [h2, integral_prod_symm _ h, ← k2]

/-- Gaussian moments -/
noncomputable def gm (n : ℕ) : ℝ := ∫ t : ℝ, t ^ n * Real.exp (-t ^ 2)

lemma gm_int (n : ℕ) : Integrable fun t : ℝ => t ^ n * Real.exp (-t ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Real.rpow_natCast]
  ring_nf

lemma gm_rec (m : ℕ) : gm (m + 1) = m / 2 * gm (m - 1) := by
  have dv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(1 / 2) * Real.exp (-t ^ 2)) (t * Real.exp (-t ^ 2)) t := fun t => by
    have h := (((hasDerivAt_pow 2 t).neg).exp).const_mul (-(1 / 2) : ℝ)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t : ℝ => t ^ m) (u' := fun t : ℝ => m * t ^ (m - 1))
    (fun t _ => hasDerivAt_pow m t) (fun t _ => dv t) ?_ ?_ ?_
  · have e1 : gm (m + 1) = ∫ t : ℝ, t ^ m * (t * Real.exp (-t ^ 2)) := by
      unfold gm
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; ring
    rw [e1, key, ← integral_neg, gm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; ring
  · refine (gm_int (m + 1)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]; ring
  · refine ((gm_int (m - 1)).const_mul (-(m : ℝ) / 2)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]; ring
  · refine ((gm_int m).const_mul (-(1 / 2) : ℝ)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]; ring

/-- real monomials -/
noncomputable def rmon (a b c : ℕ) (x : E3) : ℝ := x 0 ^ a * x 1 ^ b * x 2 ^ c

lemma rmon_gauss (a b c : ℕ) :
    Integrable (fun x : E3 => rmon a b c x * Real.exp (-‖x‖ ^ 2)) ∧ ∫ x : E3, rmon a b c x * Real.exp (-‖x‖ ^ 2) = gm a * gm b * gm c := by
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have me := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  set f : Fin 3 → ℝ → ℝ := fun i t => t ^ (![a, b, c] i) * Real.exp (-t ^ 2) with hf
  have e : ∀ x : E3, rmon a b c x * Real.exp (-‖x‖ ^ 2) = (fun y : Fin 3 → ℝ => ∏ i, f i (y i)) ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm x) := by
    intro x
    have e1 : ∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm x i = x i := fun i => rfl
    simp only [e1, Fin.prod_univ_three, hf, Matrix.cons_val, rmon]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = -x 0 ^ 2 + -x 1 ^ 2 + -x 2 ^ 2 by ring, Real.exp_add, Real.exp_add]
    ring
  have i1 : Integrable fun y : Fin 3 → ℝ => ∏ i, f i (y i) := Integrable.fintype_prod fun i => gm_int _
  simp only [e]
  constructor
  · exact (h.integrable_comp_emb me).2 i1
  · rw [h.integral_comp me (fun y : Fin 3 → ℝ => ∏ i, f i (y i)), integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
    rfl

/-- radial Gaussian moments -/
noncomputable def rm (n : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (n + 2) * Real.exp (-r ^ 2)

lemma rm_pos (n : ℕ) : 0 < rm n := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((n + 2 : ℕ) : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  unfold rm
  rw [h]
  have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))

lemma rmon_smul (a b c : ℕ) (r : ℝ) (x : E3) : rmon a b c (r • x) = r ^ (a + b + c) * rmon a b c x := by
  unfold rmon
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- moments of the sphere -/
noncomputable def sI (a b c : ℕ) : ℝ := ∫ ω, rmon a b c ω.1 ∂sg

lemma sI_eq (a b c : ℕ) : sI a b c * rm (a + b + c) = gm a * gm b * gm c := by
  obtain ⟨h1, h2⟩ := rmon_gauss a b c
  have h := (polar (F := fun x => ((rmon a b c x * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)) h1.ofReal).2
  have e : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) ^ 2 * ∫ ω : sphere (0 : E3) 1, ((rmon a b c (r • ω.1) * Real.exp (-‖r • ω.1‖ ^ 2) : ℝ) : ℂ) ∂sg =
      ((r ^ (a + b + c + 2) * Real.exp (-r ^ 2) * sI a b c : ℝ) : ℂ) := by
    intro r hr
    have e1 : ∀ ω : sphere (0 : E3) 1, rmon a b c (r • ω.1) * Real.exp (-‖r • ω.1‖ ^ 2) =
        r ^ (a + b + c) * Real.exp (-r ^ 2) * rmon a b c ω.1 := fun ω => by
      have : ‖ω.1‖ = 1 := by simpa using ω.2
      rw [rmon_smul, norm_smul, this, mul_one, Real.norm_eq_abs, sq_abs]; ring
    simp only [e1]
    have e2 : ∫ ω : sphere (0 : E3) 1, ((r ^ (a + b + c) * Real.exp (-r ^ 2) * rmon a b c ω.1 : ℝ) : ℂ) ∂sg =
        ((r ^ (a + b + c) * Real.exp (-r ^ 2) * sI a b c : ℝ) : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ) (μ := sg)).trans ?_
      have e3 : ∫ ω : sphere (0 : E3) 1, r ^ (a + b + c) * Real.exp (-r ^ 2) * rmon a b c ω.1 ∂sg =
          r ^ (a + b + c) * Real.exp (-r ^ 2) * sI a b c := integral_const_mul _ _
      exact congrArg _ e3
    rw [e2]
    push_cast
    ring
  have h3 : ((∫ x : E3, rmon a b c x * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) =
      ((∫ r in Ioi (0 : ℝ), r ^ (a + b + c + 2) * Real.exp (-r ^ 2) * sI a b c : ℝ) : ℂ) := by
    refine (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure E3))).symm.trans (h.trans ?_)
    rw [setIntegral_congr_fun measurableSet_Ioi e]
    exact integral_ofReal (𝕜 := ℂ)
  rw [integral_mul_const, h2] at h3
  have h' := Complex.ofReal_injective h3
  rw [h', rm, mul_comm]

/-- rotation invariance -/
lemma sI_rot (a b c : ℕ) : (b : ℝ) * sI (a + 1) (b - 1) c = a * sI (a - 1) (b + 1) c := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp
    · have h := sI_eq (a - 1) (0 + 1) c
      rw [gm_rec 0] at h
      have := (mul_eq_zero.1 (h.trans (by simp))).resolve_right (rm_pos _).ne'
      rw [this]; simp
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h := sI_eq (0 + 1) (b - 1) c
    rw [gm_rec 0] at h
    have := (mul_eq_zero.1 (h.trans (by simp))).resolve_right (rm_pos _).ne'
    rw [this]; simp
  have h1 := sI_eq (a + 1) (b - 1) c
  have h2 := sI_eq (a - 1) (b + 1) c
  rw [show a + 1 + (b - 1) + c = a + b + c by omega, gm_rec] at h1
  rw [show a - 1 + (b + 1) + c = a + b + c by omega, gm_rec] at h2
  refine mul_right_cancel₀ (rm_pos (a + b + c)).ne' ?_
  linear_combination (b : ℝ) * h1 - (a : ℝ) * h2

lemma sI_swap (a b c : ℕ) : sI a b c = sI b a c ∧ sI a b c = sI a c b := by
  have h1 := sI_eq a b c
  have h2 := sI_eq b a c
  have h3 := sI_eq a c b
  rw [show b + a + c = a + b + c by omega] at h2
  rw [show a + c + b = a + b + c by omega] at h3
  constructor <;> refine mul_right_cancel₀ (rm_pos (a + b + c)).ne' ?_
  · linear_combination h1 - h2
  · linear_combination h1 - h3

lemma rmon_cont (a b c : ℕ) : Continuous (rmon a b c) := by
  unfold rmon
  have hx : ∀ i : Fin 3, Continuous fun x : E3 => x i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (((hx 0).pow a).mul ((hx 1).pow b)).mul ((hx 2).pow c)

lemma sg_int {f : E3 → ℂ} (cf : Continuous f) : Integrable (fun ω : sphere (0 : E3) 1 => f ω.1) sg :=
  (cf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sg_int' {f : E3 → ℝ} (cf : Continuous f) : Integrable (fun ω : sphere (0 : E3) 1 => f ω.1) sg :=
  (cf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- raising a degree by two -/
lemma sI_up (a b c : ℕ) : sI (a + 2) b c = (a + 1) / (a + b + c + 3) * sI a b c := by
  have h0 := sI_eq (a + 2) b c
  have h1 := sI_eq a (b + 2) c
  have h2 := sI_eq a b (c + 2)
  have h := sI_eq a b c
  rw [show a + 2 + b + c = a + b + c + 2 by omega, show a + 2 = (a + 1) + 1 by omega, gm_rec, Nat.add_sub_cancel] at h0
  rw [show a + (b + 2) + c = a + b + c + 2 by omega, show b + 2 = (b + 1) + 1 by omega, gm_rec, Nat.add_sub_cancel] at h1
  rw [show a + b + (c + 2) = a + b + c + 2 by omega, show c + 2 = (c + 1) + 1 by omega, gm_rec, Nat.add_sub_cancel] at h2
  have hs : sI a b c = sI (a + 2) b c + sI a (b + 2) c + sI a b (c + 2) := by
    have i0 := sg_int' (rmon_cont (a + 2) b c)
    have i1 := sg_int' (rmon_cont a (b + 2) c)
    have i2 := sg_int' (rmon_cont a b (c + 2))
    have j1 : sI (a + 2) b c + sI a (b + 2) c = ∫ ω, (rmon (a + 2) b c ω.1 + rmon a (b + 2) c ω.1) ∂sg := (integral_add i0 i1).symm
    have j2 : (∫ ω, (rmon (a + 2) b c ω.1 + rmon a (b + 2) c ω.1) ∂sg) + sI a b (c + 2) =
        ∫ ω, (rmon (a + 2) b c ω.1 + rmon a (b + 2) c ω.1 + rmon a b (c + 2) ω.1) ∂sg := (integral_add (i0.add i1) i2).symm
    rw [j1, j2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have n1 : ‖ω.1‖ ^ 2 = 1 := by
      have : ‖ω.1‖ = 1 := by simpa using ω.2
      rw [this]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at n1
    simp only [Real.norm_eq_abs, sq_abs] at n1
    simp only [rmon]
    linear_combination (-(ω.1 0 ^ a * ω.1 1 ^ b * ω.1 2 ^ c)) * n1
  have hp : (0 : ℝ) < a + b + c + 3 := by positivity
  have r2 := (rm_pos (a + b + c + 2)).ne'
  push_cast at h0 h1 h2
  rw [show a + 1 + 1 = a + 2 by omega] at h0
  rw [show b + 1 + 1 = b + 2 by omega] at h1
  rw [show c + 1 + 1 = c + 2 by omega] at h2
  have k : sI a b c * rm (a + b + c + 2) = (a + b + c + 3) / 2 * (gm a * gm b * gm c) := by
    rw [hs]
    linear_combination h0 + h1 + h2
  refine mul_right_cancel₀ r2 ?_
  rw [mul_assoc, k, h0]
  field_simp

lemma sI_zero : sI 0 0 0 = 4 * Real.pi := by
  have h := (volume : Measure E3).toSphere_real_apply_univ
  have h1 : sI 0 0 0 = sg.real univ := by
    unfold sI rmon
    simp
  rw [h1]
  unfold sg
  rw [h, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

end HR
#print axioms HR.polar
#print axioms HR.sI_up
#print axioms HR.sI_rot
#print axioms HR.sI_zero
