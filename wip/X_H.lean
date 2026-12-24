import X_F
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
#print axioms HE.spread
