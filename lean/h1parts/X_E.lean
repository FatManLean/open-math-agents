import X_D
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
#print axioms HE.compactness
#print axioms HE.sq_lower
