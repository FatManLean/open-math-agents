import X_A
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! The vector-field inequality: `∫ (div A / 2 - |A|²/(2a)) |f|² ≤ 1/2 ∫ a |∇f|²` for every bounded `C¹` field `A`. -/
namespace HR
open HE (e mo mo_c1 mo_sq mo_deriv sq_int)

lemma approx2 {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) :
    ∃ F : ℕ → E3 → ℂ, (∀ n, ContDiff ℝ 1 (F n)) ∧ (∀ n, MemLp (F n) 2) ∧ (∀ n α, MemLp (HE.pd (F n) α) 2) ∧
      (∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧ (∀ α, ∀ᵐ x, Tendsto (fun n => HE.pd (F n) α x) atTop (𝓝 (g α x))) ∧
      (∀ n, ∫ x, ‖F n x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2) ∧ ∀ n α, ∫ x, ‖HE.pd (F n) α x‖ ^ 2 ≤ ∫ x, ‖g α x‖ ^ 2 := by
  let η : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith⟩
  have hd : ∀ n α, HE.pd (mo (η n) f) α = mo (η n) (g α) := fun n α => funext fun x => mo_deriv (η n) h α x
  have conv : ∀ k : E3 → ℂ, LocallyIntegrable k → ∀ᵐ x, Tendsto (fun n => mo (η n) k x) atTop (𝓝 (k x)) := by
    intro k hk
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := η) (K := 2) ?_ ?_ hk
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => ?_
      show 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
      exact le_rfl
  have hloc := h.1.locallyIntegrable one_le_two
  refine ⟨fun n => mo (η n) f, fun n => mo_c1 _ hloc, fun n => (mo_sq _ h.1).1, fun n α => ?_, conv f hloc, fun α => ?_,
    fun n => (mo_sq _ h.1).2, fun n α => ?_⟩
  · rw [hd]; exact (mo_sq _ (h.2.1 α)).1
  · have := conv _ ((h.2.1 α).locallyIntegrable one_le_two)
    filter_upwards [this] with x hx
    refine hx.congr fun n => ?_
    exact (mo_deriv (η n) h α x).symm
  · rw [hd]; exact (mo_sq _ (h.2.1 α)).2

/-- Scheffé: a.e. convergence of nonnegative functions with no excess mass is `L¹` convergence -/
lemma scheffe {φ : ℕ → E3 → ℝ} {ψ : E3 → ℝ} (i : ∀ n, Integrable (φ n)) (j : Integrable ψ) (p : ∀ n x, 0 ≤ φ n x) (q : ∀ x, 0 ≤ ψ x)
    (ae : ∀ᵐ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) (le : ∀ n, ∫ x, φ n x ≤ ∫ x, ψ x) :
    Tendsto (fun n => ∫ x, |φ n x - ψ x|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, max (ψ x - φ n x) 0) atTop (𝓝 (∫ x : E3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence ψ (fun n => ?_) j (fun n => ?_) ?_
    · exact ((j.sub (i n)).pos_part).1
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [p n x]) (q x)
    · filter_upwards [ae] with x hx
      have := ((tendsto_const_nhds (x := ψ x)).sub hx).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  rw [integral_zero] at h1
  have h2 := h1.const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) h2
  have e : ∀ x, |φ n x - ψ x| = (φ n x - ψ x) + 2 * max (ψ x - φ n x) 0 := fun x => by
    rcases le_total (φ n x) (ψ x) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [e]
  have i3 : Integrable fun x => 2 * max (ψ x - φ n x) 0 := ((j.sub (i n)).pos_part).const_mul 2
  have i4 : Integrable fun x => φ n x - ψ x := (i n).sub j
  rw [integral_add i4 i3, integral_sub (i n) j, integral_const_mul]
  linarith [le n]

lemma bmul {φ : E3 → ℝ} (hφ : Integrable φ) {b : E3 → ℝ} (mb : AEStronglyMeasurable b volume) {B : ℝ} (hb : ∀ x, |b x| ≤ B) :
    Integrable fun x => b x * φ x := by
  refine (hφ.norm.const_mul B).mono' (mb.mul hφ.1) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- weighted integrals converge -/
lemma lim_mul {φ : ℕ → E3 → ℝ} {ψ : E3 → ℝ} (i : ∀ n, Integrable (φ n)) (j : Integrable ψ)
    (h : Tendsto (fun n => ∫ x, |φ n x - ψ x|) atTop (𝓝 0)) {b : E3 → ℝ} (mb : AEStronglyMeasurable b volume) {B : ℝ} (hb : ∀ x, |b x| ≤ B) :
    Tendsto (fun n => ∫ x, b x * φ n x) atTop (𝓝 (∫ x, b x * ψ x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h2 := h.const_mul B
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
  rw [Real.dist_eq, ← integral_sub (bmul (i n) mb hb) (bmul j mb hb), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (((i n).sub j).abs.const_mul B)
    (Eventually.of_forall fun x => ?_))
  simp only
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

section
variable {A : Fin 3 → E3 → ℝ} {B : ℝ} {a : E3 → ℝ} {a0 a1 : ℝ}

/-- the potential produced by the field `A` with weight `a` -/
noncomputable def pot (A : Fin 3 → E3 → ℝ) (a : E3 → ℝ) (x : E3) : ℝ :=
  (∑ α, fderiv ℝ (A α) x (e α)) / 2 - (∑ α, A α x ^ 2) / (2 * a x)

lemma field_c1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h0 : MemLp F 2) (h1 : ∀ α, MemLp (HE.pd F α) 2)
    (cA : ∀ α, ContDiff ℝ 1 (A α)) (bA : ∀ α x, |A α x| ≤ B) (bD : ∀ α x, |fderiv ℝ (A α) x (e α)| ≤ B)
    (ma : Measurable a) (h : 0 < a0) (ha : ∀ x, a0 ≤ a x ∧ a x ≤ a1) :
    ∫ x, pot A a x * ‖F x‖ ^ 2 ≤ ∫ x, a x / 2 * ∑ α, ‖HE.pd F α x‖ ^ 2 := by
  have i0 := sq_int h0
  have id1 : ∀ α, Integrable fun x => ‖HE.pd F α x‖ ^ 2 := fun α => sq_int (h1 α)
  have cp : ContDiff ℝ 1 (fun x => ‖F x‖ ^ 2) := c.norm_sq ℝ
  have cpd : ∀ α, Continuous (HE.pd F α) := fun α => (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dF : ∀ α x, fderiv ℝ (fun x => ‖F x‖ ^ 2) x (e α) = 2 * inner ℝ (F x) (HE.pd F α x) := by
    intro α x
    have := (((c.differentiable one_ne_zero) x).hasFDerivAt.norm_sq).fderiv
    rw [this]
    show (2 • ((innerSL ℝ) (F x) ∘SL fderiv ℝ F x)) (e α) = _
    rw [two_smul, two_mul]
    rfl
  have iin : ∀ α, Integrable fun x => 2 * inner ℝ (F x) (HE.pd F α x) := by
    intro α
    refine (i0.add (id1 α)).mono' (continuous_const.mul (c.continuous.inner (cpd α))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hin : |inner ℝ (F x) (HE.pd F α x)| ≤ ‖F x‖ * ‖HE.pd F α x‖ := abs_real_inner_le_norm _ _
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖F x‖ - ‖HE.pd F α x‖)]
  have cD : ∀ α, Continuous fun x => fderiv ℝ (A α) x (e α) := fun α => ((cA α).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have j1 : ∀ α, Integrable fun x => A α x * (2 * inner ℝ (F x) (HE.pd F α x)) := fun α =>
    bmul (iin α) (cA α).continuous.aestronglyMeasurable (bA α)
  have j2 : ∀ α, Integrable fun x => fderiv ℝ (A α) x (e α) * ‖F x‖ ^ 2 := fun α => bmul i0 (cD α).aestronglyMeasurable (bD α)
  have j3 : ∀ α, Integrable fun x => A α x * ‖F x‖ ^ 2 := fun α => bmul i0 (cA α).continuous.aestronglyMeasurable (bA α)
  have ibp : ∀ α, ∫ x, fderiv ℝ (A α) x (e α) * ‖F x‖ ^ 2 = -∫ x, A α x * (2 * inner ℝ (F x) (HE.pd F α x)) := by
    intro α
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (f := fun x => ‖F x‖ ^ 2) (g := A α) (v := e α)
      (by simp only [dF]; exact (j1 α).congr (Eventually.of_forall fun x => mul_comm _ _))
      ((j2 α).congr (Eventually.of_forall fun x => mul_comm _ _)) ((j3 α).congr (Eventually.of_forall fun x => mul_comm _ _))
      (fun x _ => (cp.differentiable one_ne_zero) x) (fun x _ => ((cA α).differentiable one_ne_zero) x)
    simp only [dF] at this
    rw [← integral_congr_ae (Eventually.of_forall fun x => mul_comm (‖F x‖ ^ 2) _), this]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have ap : ∀ x, 0 < a x := fun x => h.trans_le (ha x).1
  have k1 : ∀ α, Integrable fun x => A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2 := fun α => by
    refine bmul (B := B ^ 2 / (2 * a0)) i0 (((cA α).continuous.pow 2).measurable.div (ma.const_mul 2)).aestronglyMeasurable fun x => ?_
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [ap x]))]
    have h3 : A α x ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bA α x) 2
    exact div_le_div₀ (sq_nonneg _) h3 (by positivity) (by linarith [(ha x).1])
  have k2 : ∀ α, Integrable fun x => a x / 2 * ‖HE.pd F α x‖ ^ 2 := fun α => by
    refine bmul (B := a1 / 2) (id1 α) (ma.div_const 2).aestronglyMeasurable fun x => ?_
    rw [abs_of_nonneg (by linarith [ap x])]; linarith [(ha x).2]
  have key : ∀ α, ∫ x, (fderiv ℝ (A α) x (e α) * ‖F x‖ ^ 2) / 2 - A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2 ≤ ∫ x, a x / 2 * ‖HE.pd F α x‖ ^ 2 := by
    intro α
    have j4 : Integrable fun x => -(A α x * (2 * inner ℝ (F x) (HE.pd F α x))) / 2 := (j1 α).neg.div_const 2
    rw [integral_sub ((j2 α).div_const 2) (k1 α), integral_div, ibp α, ← integral_neg, ← integral_div, ← integral_sub j4 (k1 α)]
    refine integral_mono (j4.sub (k1 α)) (k2 α) fun x => ?_
    simp only
    have hin : |inner ℝ (F x) (HE.pd F α x)| ≤ ‖F x‖ * ‖HE.pd F α x‖ := abs_real_inner_le_norm _ _
    have h4 : -(A α x * (2 * inner ℝ (F x) (HE.pd F α x))) / 2 ≤ |A α x| * (‖F x‖ * ‖HE.pd F α x‖) := by
      have : -(A α x * (2 * inner ℝ (F x) (HE.pd F α x))) / 2 = -(A α x * inner ℝ (F x) (HE.pd F α x)) := by ring
      rw [this]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hin (abs_nonneg _)
    have h5 : |A α x| * (‖F x‖ * ‖HE.pd F α x‖) ≤ A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2 + a x / 2 * ‖HE.pd F α x‖ ^ 2 := by
      have h6 : A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2 + a x / 2 * ‖HE.pd F α x‖ ^ 2 - |A α x| * (‖F x‖ * ‖HE.pd F α x‖) =
          (|A α x| * ‖F x‖ - a x * ‖HE.pd F α x‖) ^ 2 / (2 * a x) := by
        have := (ap x).ne'
        rw [← sq_abs (A α x)]
        field_simp
        ring
      have h7 : 0 ≤ (|A α x| * ‖F x‖ - a x * ‖HE.pd F α x‖) ^ 2 / (2 * a x) := div_nonneg (sq_nonneg _) (by linarith [ap x])
      linarith
    linarith
  have s1 : ∀ x, pot A a x * ‖F x‖ ^ 2 = ∑ α, ((fderiv ℝ (A α) x (e α) * ‖F x‖ ^ 2) / 2 - A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2) := fun x => by
    unfold pot
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]; ring
  have s2 : ∀ x, a x / 2 * ∑ α, ‖HE.pd F α x‖ ^ 2 = ∑ α, a x / 2 * ‖HE.pd F α x‖ ^ 2 := fun x => Finset.mul_sum _ _ _
  simp only [s1, s2]
  have j5 : ∀ α, Integrable fun x => (fderiv ℝ (A α) x (e α) * ‖F x‖ ^ 2) / 2 - A α x ^ 2 / (2 * a x) * ‖F x‖ ^ 2 := fun α =>
    ((j2 α).div_const 2).sub (k1 α)
  rw [integral_finsetSum _ fun α _ => j5 α, integral_finsetSum _ fun α _ => k2 α]
  exact Finset.sum_le_sum fun α _ => key α

/-- **The vector-field inequality** in `H¹`. -/
theorem field {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : IsH1 f g)
    (cA : ∀ α, ContDiff ℝ 1 (A α)) (bA : ∀ α x, |A α x| ≤ B) (bD : ∀ α x, |fderiv ℝ (A α) x (e α)| ≤ B)
    (ma : Measurable a) (h : 0 < a0) (ha : ∀ x, a0 ≤ a x ∧ a x ≤ a1) :
    ∫ x, pot A a x * ‖f x‖ ^ 2 ≤ ∫ x, a x / 2 * ∑ α, ‖g α x‖ ^ 2 := by
  obtain ⟨F, c, m0, m1, ae0, ae1, n0, n1⟩ := approx2 hf
  have ap : ∀ x, 0 < a x := fun x => h.trans_le (ha x).1
  have cD : ∀ α, Continuous fun x => fderiv ℝ (A α) x (e α) := fun α => ((cA α).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mp : AEStronglyMeasurable (pot A a) volume := by
    unfold pot
    refine Measurable.aestronglyMeasurable (Measurable.sub ?_ ?_)
    · exact (Finset.measurable_fun_sum _ fun α _ => (cD α).measurable).div_const 2
    · exact (Finset.measurable_fun_sum _ fun α _ => ((cA α).continuous.pow 2).measurable).div (ma.const_mul 2)
  have bp : ∀ x, |pot A a x| ≤ 3 * |B| / 2 + 3 * B ^ 2 / (2 * a0) := fun x => by
    unfold pot
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine (Finset.sum_le_sum fun α _ => (bD α x).trans (le_abs_self B)).trans ?_
      simp
    · have h3 : ∑ α, A α x ^ 2 ≤ 3 * B ^ 2 := by
        refine (Finset.sum_le_sum fun α _ => ?_).trans (le_of_eq (b := ∑ _α : Fin 3, B ^ 2) ?_)
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bA α x) 2
        · simp
      rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [ap x]))]
      exact div_le_div₀ (by positivity) h3 (by positivity) (by linarith [(ha x).1])
  have t0 := lim_mul (fun n => sq_int (m0 n)) (sq_int hf.1)
    (scheffe (fun n => sq_int (m0 n)) (sq_int hf.1) (fun _ _ => by positivity) (fun _ => by positivity) (by
      filter_upwards [ae0] with x hx; exact (hx.norm).pow 2) n0) mp bp
  have ma2 : AEStronglyMeasurable (fun x => a x / 2) (volume : Measure E3) := (ma.div_const 2).aestronglyMeasurable
  have ba2 : ∀ x, |a x / 2| ≤ a1 / 2 := fun x => by rw [abs_of_nonneg (by linarith [ap x])]; linarith [(ha x).2]
  have t1 : ∀ α, Tendsto (fun n => ∫ x, a x / 2 * ‖HE.pd (F n) α x‖ ^ 2) atTop (𝓝 (∫ x, a x / 2 * ‖g α x‖ ^ 2)) := fun α =>
    lim_mul (fun n => sq_int (m1 n α)) (sq_int (hf.2.1 α))
      (scheffe (fun n => sq_int (m1 n α)) (sq_int (hf.2.1 α)) (fun _ _ => by positivity) (fun _ => by positivity) (by
        filter_upwards [ae1 α] with x hx; exact (hx.norm).pow 2) (fun n => n1 n α)) ma2 ba2
  have s : ∀ (G : Fin 3 → E3 → ℂ), (∀ α, MemLp (G α) 2) → ∫ x, a x / 2 * ∑ α, ‖G α x‖ ^ 2 = ∑ α, ∫ x, a x / 2 * ‖G α x‖ ^ 2 := by
    intro G hG
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun α _ => bmul (sq_int (hG α)) ma2 ba2
  have t2 := tendsto_finsetSum Finset.univ fun α _ => t1 α
  rw [← s g hf.2.1] at t2
  refine le_of_tendsto_of_tendsto' t0 t2 fun n => ?_
  rw [← s (HE.pd (F n)) (m1 n)]
  exact field_c1 (c n) (m0 n) (m1 n) cA bA bD ma h ha
end
end HR
#print axioms HR.field
