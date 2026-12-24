import X_B
import X_C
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
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : SecondCountableTopology (Lp ℂ 2 (volume : Measure E3)) := inferInstance
  haveI : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure E3)) := inferInstance
  obtain ⟨a, _, k, hk, ht⟩ := WeakDual.isSeqCompact_closedBall ℂ (Lp ℂ 2 (volume : Measure E3)) 0 (√C) hΦ
  let v0 : Lp ℂ 2 (volume : Measure E3) := (InnerProductSpace.toDual ℂ _).symm (WeakDual.toStrongDual a)
  refine ⟨k, hk, v0, Lp.memLp v0, fun q hq => ?_⟩
  have h1 := (WeakDual.tendsto_iff_forall_eval_tendsto_topDualPairing.1 ht) (hq.toLp q)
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
#print axioms HE.weakFam
#print axioms HE.local_strong
