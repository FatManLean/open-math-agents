import Z_A
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate Convolution
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd)

/-- monomials -/
noncomputable def mon (a b c : ℕ) (x : E3) : ℂ := (x 0 : ℂ) ^ a * (x 1 : ℂ) ^ b * (x 2 : ℂ) ^ c

/-- polynomials of degree at most `n` -/
noncomputable def Vn (n : ℕ) : Submodule ℂ (E3 → ℂ) := Submodule.span ℂ {f | ∃ a b c, a + b + c ≤ n ∧ f = mon a b c}

lemma mon_mem {a b c n : ℕ} (h : a + b + c ≤ n) : mon a b c ∈ Vn n := Submodule.subset_span ⟨a, b, c, h, rfl⟩

lemma vn_mono {m n : ℕ} (h : m ≤ n) : Vn m ≤ Vn n := by
  refine Submodule.span_mono ?_
  rintro f ⟨a, b, c, k, rfl⟩
  exact ⟨a, b, c, k.trans h, rfl⟩

lemma mon_mul (a b c a' b' c' : ℕ) : mon a b c * mon a' b' c' = mon (a + a') (b + b') (c + c') := by
  funext x
  simp only [Pi.mul_apply, mon]
  ring

lemma vn_mul {m n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Vn m) (hg : g ∈ Vn n) : f * g ∈ Vn (m + n) := by
  refine Submodule.span_induction (p := fun f _ => f * g ∈ Vn (m + n)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, h, rfl⟩
    refine Submodule.span_induction (p := fun g _ => mon a b c * g ∈ Vn (m + n)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a', b', c', h', rfl⟩
      rw [mon_mul]
      exact mon_mem (by omega)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro p q _ _ hp hq
      rw [mul_add]; exact Submodule.add_mem _ hp hq
    · intro r p _ hp
      rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [add_mul]; exact Submodule.add_mem _ hp hq
  · intro r p _ hp
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hp

lemma vn_cont {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : ContDiff ℝ 1 f := by
  refine Submodule.span_induction (p := fun f _ => ContDiff ℝ 1 f) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, _, rfl⟩
    have hx : ∀ i : Fin 3, ContDiff ℝ 1 fun x : E3 => ((x i : ℝ) : ℂ) := fun i =>
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (((hx 0).pow a).mul ((hx 1).pow b)).mul ((hx 2).pow c)
  · exact contDiff_const
  · intro p q _ _ hp hq
    exact hp.add hq
  · intro r p _ hp
    exact contDiff_const.smul hp

/-- functions `∑ aⱼ(x) bⱼ(y)` with polynomials `aⱼ` -/
def Sep (F : E3 → E3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (N : ℕ) (a b : ι → E3 → ℂ), (∀ j, a j ∈ Vn N) ∧ (∀ j, Continuous (b j)) ∧
    ∀ x y, F x y = ∑ j, a j x * b j y

lemma sep_mul {F G : E3 → E3 → ℂ} (hF : Sep F) (hG : Sep G) : Sep fun x y => F x y * G x y := by
  obtain ⟨ι, i1, N, a, b, ha, hb, h⟩ := hF
  obtain ⟨κ, i2, M, a', b', ha', hb', h'⟩ := hG
  refine ⟨ι × κ, inferInstance, N + M, fun p => a p.1 * a' p.2, fun p y => b p.1 y * b' p.2 y,
    fun p => vn_mul (ha _) (ha' _), fun p => (hb _).mul (hb' _), fun x y => ?_⟩
  simp only [h, h']
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply]
  ring

lemma sep_pow {F : E3 → E3 → ℂ} (hF : Sep F) (n : ℕ) : Sep fun x y => F x y ^ n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, 0, fun _ => mon 0 0 0, fun _ _ => 1, fun _ => mon_mem le_rfl, fun _ => continuous_const, fun x y => ?_⟩
    simp [mon]
  | succ n ih =>
    simp only [pow_succ]
    exact sep_mul ih hF

/-- the peak kernel -/
noncomputable def pk (R : ℝ) (z : E3) : ℝ := 1 - ‖z‖ ^ 2 / (2 * R) ^ 2

lemma pk_cont (R : ℝ) : Continuous (pk R) := by unfold pk; fun_prop

lemma sep_pk (R : ℝ) : Sep fun x y => (pk R (x - y) : ℂ) := by
  set D : ℂ := ((((2 * R) ^ 2)⁻¹ : ℝ) : ℂ) with hD
  refine ⟨Fin 5, inferInstance, 2,
    ![mon 0 0 0, mon 1 0 0, mon 0 1 0, mon 0 0 1, mon 2 0 0 + mon 0 2 0 + mon 0 0 2],
    ![fun y => 1 - ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2) * D, fun y => 2 * (y 0 : ℂ) * D, fun y => 2 * (y 1 : ℂ) * D,
      fun y => 2 * (y 2 : ℂ) * D, fun _ => -D], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact mon_mem (by norm_num)
    · exact mon_mem (by norm_num)
    · exact mon_mem (by norm_num)
    · exact mon_mem (by norm_num)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (mon_mem (by norm_num)) (mon_mem (by norm_num))) (mon_mem (by norm_num))
  · have hx : ∀ i : Fin 3, Continuous fun x : E3 => ((x i : ℝ) : ℂ) := fun i =>
      Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    intro j
    fin_cases j
    · exact continuous_const.sub ((((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).mul continuous_const)
    · exact (continuous_const.mul h0).mul continuous_const
    · exact (continuous_const.mul h1).mul continuous_const
    · exact (continuous_const.mul h2).mul continuous_const
    · exact continuous_const
  · intro x y
    have e : ((pk R (x - y) : ℝ) : ℂ) = 1 - (((x 0 : ℂ) - y 0) ^ 2 + ((x 1 : ℂ) - y 1) ^ 2 + ((x 2 : ℂ) - y 2) ^ 2) * D := by
      unfold pk
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hD, div_eq_mul_inv]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      push_cast
      ring
    show ((pk R (x - y) : ℝ) : ℂ) = _
    rw [e]
    simp only [Fin.sum_univ_five, Matrix.cons_val, Pi.add_apply, mon]
    ring

/-- normalisation of the peak kernel -/
noncomputable def pn (R : ℝ) (n : ℕ) : ℝ := ∫ z in closedBall (0 : E3) (2 * R), pk R z ^ n

/-- smoothing by the peak kernel -/
noncomputable def sm (R : ℝ) (n : ℕ) (g : E3 → ℂ) (x : E3) : ℂ := (pn R n)⁻¹ • ∫ z, pk R z ^ n • g (x - z)

lemma sm_poly (R : ℝ) (n : ℕ) {g : E3 → ℂ} (cg : Continuous g) (sg : HasCompactSupport g) : ∃ N, sm R n g ∈ Vn N := by
  obtain ⟨ι, i1, N, a, b, ha, hb, h⟩ := sep_pow (sep_pk R) n
  refine ⟨N, ?_⟩
  have i : ∀ j, Integrable fun y => b j y * g y := fun j => ((hb j).mul cg).integrable_of_hasCompactSupport sg.mul_left
  have e : sm R n g = ∑ j, (((pn R n)⁻¹ : ℝ) * ∫ y, b j y * g y : ℂ) • a j := by
    funext x
    have e1 : ∫ z, pk R z ^ n • g (x - z) = ∫ y, pk R (x - y) ^ n • g y := by
      rw [← integral_sub_left_eq_self (fun y => pk R (x - y) ^ n • g y) volume x]
      simp only [sub_sub_cancel]
    have e2 : ∀ y, pk R (x - y) ^ n • g y = ∑ j, a j x * (b j y * g y) := fun y => by
      have : ((pk R (x - y) : ℝ) : ℂ) ^ n = ∑ j, a j x * b j y := h x y
      rw [Complex.real_smul, Complex.ofReal_pow, this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold sm
    rw [e1]
    simp only [e2]
    rw [integral_finsetSum _ fun j _ => (i j).const_mul _, Finset.sum_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ha j)

lemma sm_set {R : ℝ} (n : ℕ) {g : E3 → ℂ} (z0 : ∀ x, x ∉ closedBall (0 : E3) R → g x = 0) {x : E3} (hx : x ∈ closedBall (0 : E3) R) :
    ∫ z, pk R z ^ n • g (x - z) = ∫ z in closedBall (0 : E3) (2 * R), pk R z ^ n • g (x - z) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [z0 (x - z), smul_zero]
  rw [mem_closedBall_zero_iff] at hx hz ⊢
  intro h
  apply hz
  calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    _ ≤ 2 * R := by linarith

lemma pk_nn {R : ℝ} (hR : 0 < R) {z : E3} (hz : z ∈ closedBall (0 : E3) (2 * R)) : 0 ≤ pk R z := by
  rw [mem_closedBall_zero_iff] at hz
  unfold pk
  have : ‖z‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h2 : ‖z‖ ^ 2 / (2 * R) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 this
  linarith

lemma sm_lim {R : ℝ} (hR : 0 < R) {g : E3 → ℂ} (cg : Continuous g) (z0 : ∀ x, x ∉ closedBall (0 : E3) R → g x = 0) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) : Tendsto (fun n => sm R n g x) atTop (𝓝 (g x)) := by
  have key := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn (μ := (volume : Measure E3))
    (isCompact_closedBall (0 : E3) (2 * R)) (c := pk R) (x₀ := 0) (g := fun z => g (x - z)) (pk_cont R).continuousOn
    (fun y _ hy => ?_) (fun y hy => pk_nn hR hy) (by simp [pk]) ?_ (by fun_prop)
  · simp only [sub_zero] at key
    refine key.congr fun n => ?_
    unfold sm pn
    rw [sm_set n z0 hx]
  · unfold pk
    have : 0 < ‖y‖ := norm_pos_iff.2 hy
    have : 0 < ‖y‖ ^ 2 / (2 * R) ^ 2 := by positivity
    have e0 : ‖(0 : E3)‖ ^ 2 / (2 * R) ^ 2 = 0 := by simp
    rw [e0]
    linarith
  · exact subset_closure (ball_subset_interior_closedBall (mem_ball_self (by positivity)))

lemma sm_bound {R : ℝ} (hR : 0 < R) (n : ℕ) {g : E3 → ℂ} (z0 : ∀ x, x ∉ closedBall (0 : E3) R → g x = 0) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) {x : E3} (hx : x ∈ closedBall (0 : E3) R) : ‖sm R n g x‖ ≤ B := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ip : IntegrableOn (fun z => pk R z ^ n) (closedBall (0 : E3) (2 * R)) :=
    ((pk_cont R).pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h0 : 0 ≤ pn R n := setIntegral_nonneg measurableSet_closedBall fun z hz => pow_nonneg (pk_nn hR hz) n
  have h1 : ‖∫ z in closedBall (0 : E3) (2 * R), pk R z ^ n • g (x - z)‖ ≤ pn R n * B := by
    unfold pn
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (ip.mul_const B) ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun z hz => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (pk_nn hR hz) n)]
    exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (pk_nn hR hz) n)
  unfold sm
  rw [sm_set n z0 hx, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg h0]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using B0
  · rw [inv_mul_le_iff₀ h]; exact h1

lemma sm_deriv (R : ℝ) (n : ℕ) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) (α : Fin 3) (x : E3) :
    pd (sm R n u) α x = sm R n (pd u α) x := by
  have lk : LocallyIntegrable (fun z : E3 => pk R z ^ n) volume := ((pk_cont R).pow n).locallyIntegrable
  have h := su.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) lk cu x
  have h2 := (h.const_smul (pn R n)⁻¹).fderiv
  have e : sm R n u = (pn R n)⁻¹ • ((fun z : E3 => pk R z ^ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
    funext y; rfl
  unfold pd
  rw [e, h2, ContinuousLinearMap.smul_apply, convolution_precompR_apply _ lk (su.fderiv ℝ) (cu.continuous_fderiv one_ne_zero)]
  rfl

/-- **`C¹` approximation by polynomials on a ball** -/
theorem poly_approx {R : ℝ} (hR : 0 < R) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : tsupport u ⊆ closedBall (0 : E3) R) :
    ∃ (p : ℕ → E3 → ℂ) (B : ℝ), (∀ n, ∃ N, p n ∈ Vn N) ∧
      (∀ n, ∀ x ∈ closedBall (0 : E3) R, ‖p n x‖ ≤ B ∧ ∀ α, ‖pd (p n) α x‖ ≤ B) ∧
      ∀ x ∈ closedBall (0 : E3) R, Tendsto (fun n => p n x) atTop (𝓝 (u x)) ∧
        ∀ α, Tendsto (fun n => pd (p n) α x) atTop (𝓝 (pd u α x)) := by
  have hc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    ((subset_tsupport u).trans su)
  have z0 : ∀ x, x ∉ closedBall (0 : E3) R → u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (su h)
  have z1 : ∀ α x, x ∉ closedBall (0 : E3) R → pd u α x = 0 := fun α x hx => by
    have : fderiv ℝ u x = 0 := by
      by_contra h
      exact hx (su (support_fderiv_subset ℝ h))
    unfold pd
    rw [this]; rfl
  have c1 : ∀ α, Continuous (pd u α) := fun α => (cu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have s1 : ∀ α, HasCompactSupport (pd u α) := fun α => HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    fun x hx => by_contra fun h => hx (z1 α x h)
  obtain ⟨B0, h0⟩ := hc.exists_bound_of_continuous cu.continuous
  choose B1 h1 using fun α => (s1 α).exists_bound_of_continuous (c1 α)
  refine ⟨fun n => sm R n u, max B0 (max (B1 0) (max (B1 1) (B1 2))), fun n => sm_poly R n cu.continuous hc,
    fun n x hx => ⟨?_, fun α => ?_⟩, fun x hx => ⟨sm_lim hR cu.continuous z0 hx, fun α => ?_⟩⟩
  · exact (sm_bound hR n z0 h0 hx).trans (le_max_left _ _)
  · rw [sm_deriv R n cu hc]
    refine (sm_bound hR n (z1 α) (h1 α) hx).trans ?_
    fin_cases α <;> simp
  · simp only [sm_deriv R _ cu hc]
    exact sm_lim hR (c1 α) (z1 α) hx

end HR
#print axioms HR.poly_approx
