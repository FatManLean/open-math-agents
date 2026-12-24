import X_A
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- total squared norm of the weak gradient -/
noncomputable def kin (g : Fin 3 → E3 → ℂ) : ℝ := ∑ α, ∫ x, ‖g α x‖ ^ 2
lemma kin_nonneg (g : Fin 3 → E3 → ℂ) : 0 ≤ kin g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma sum_sq_e3 (x : E3) : ∑ α, x α ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### Hardy's inequality -/

noncomputable def den (κ : ℝ) (a x : E3) : ℝ := ‖x - a‖ ^ 2 + κ ^ 2
noncomputable def vf (κ : ℝ) (a : E3) (α : Fin 3) (x : E3) : ℝ := (x α - a α) / den κ a x

lemma den_pos {κ : ℝ} (hκ : 0 < κ) (a x : E3) : 0 < den κ a x := by unfold den; positivity

lemma vf_deriv {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) :
    HasFDerivAt (vf κ a α) ((den κ a x)⁻¹ • (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) -
      ((x α - a α) / den κ a x ^ 2) • ((2 : ℝ) • innerSL ℝ (x - a))) x := by
  have hd := den_pos hκ a x
  have h1 : HasFDerivAt (fun x : E3 => x α - a α) (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj α : E3 →L[ℝ] ℝ).hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (den κ a) ((2 : ℝ) • innerSL ℝ (x - a)) x := by
    have h3 : HasFDerivAt (fun x : E3 => x - a) (ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).sub_const a
    have h4 := (h3.norm_sq).add_const (κ ^ 2)
    refine h4.congr_fderiv ?_
    ext v
    simp
  have h5 := h1.mul ((hasFDerivAt_inv hd.ne').comp x h2)
  have h6 : vf κ a α = fun x => (x α - a α) * (den κ a x)⁻¹ := by
    funext x; unfold vf; rw [div_eq_mul_inv]
  rw [h6]
  refine HasFDerivAt.congr_fderiv h5 ?_
  ext v
  simp
  field_simp
  ring

lemma vf_div {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) :
    fderiv ℝ (vf κ a α) x (e α) = (den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2 := by
  rw [(vf_deriv hκ a α x).fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_single_right]
  simp
  ring

lemma vf_bd {κ : ℝ} (hκ : 0 < κ) (a : E3) (α : Fin 3) (x : E3) : (x α - a α) ^ 2 ≤ den κ a x := by
  have h := sum_sq_e3 (x - a)
  have h1 : (x α - a α) ^ 2 ≤ ∑ β, (x - a) β ^ 2 :=
    Finset.single_le_sum (f := fun β => (x - a) β ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ α)
  rw [h] at h1
  unfold den
  nlinarith [sq_nonneg κ]

lemma den_cont (κ : ℝ) (a : E3) : Continuous (den κ a) := by unfold den; fun_prop

lemma hardy_c1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h0 : MemLp F 2) (h1 : ∀ α, MemLp (pd F α) 2)
    {κ : ℝ} (hκ : 0 < κ) (a : E3) :
    Integrable (fun x => ‖F x‖ ^ 2 / den κ a x) ∧ ∫ x, ‖F x‖ ^ 2 / den κ a x ≤ 4 * kin (pd F) := by
  have dc := den_cont κ a
  have dp := den_pos hκ a
  have i0 := sq_int h0
  have id1 : ∀ α, Integrable fun x => ‖pd F α x‖ ^ 2 := fun α => sq_int (h1 α)
  have cp : ContDiff ℝ 1 (fun x => ‖F x‖ ^ 2) := c.norm_sq ℝ
  have cpd : ∀ α, Continuous (pd F α) := fun α => (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dle : ∀ x, κ ^ 2 ≤ den κ a x := fun x => by unfold den; nlinarith [sq_nonneg ‖x - a‖]
  have ipd : Integrable (fun x => ‖F x‖ ^ 2 / den κ a x) := by
    refine (i0.const_mul (κ ^ 2)⁻¹).mono (c.continuous.norm.pow 2 |>.div dc fun x => (dp x).ne').aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have := dp x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (dle x)) (by positivity)
  have dF : ∀ α x, fderiv ℝ (fun x => ‖F x‖ ^ 2) x (e α) = 2 * inner ℝ (F x) (pd F α x) := by
    intro α x
    have := (((c.differentiable one_ne_zero) x).hasFDerivAt.norm_sq).fderiv
    rw [this]
    simp
  have cvf : ∀ α, Continuous (vf κ a α) := fun α => by
    unfold vf; exact Continuous.div (by fun_prop) dc fun x => (dp x).ne'
  have i1 : ∀ α, Integrable fun x => fderiv ℝ (fun x => ‖F x‖ ^ 2) x (e α) * vf κ a α x := by
      intro α
      simp only [dF]
      refine ((ipd.add (id1 α)).const_mul 1).mono ?_ (Eventually.of_forall fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        exact (continuous_const.mul (c.continuous.inner (cpd α))).mul (cvf α)
      · have hd := dp x
        have hin : |inner ℝ (F x) (pd F α x)| ≤ ‖F x‖ * ‖pd F α x‖ := abs_real_inner_le_norm _ _
        simp only [Pi.add_apply, one_mul]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _) (by positivity), abs_mul, abs_mul, abs_two]
        have hv : |vf κ a α x| ≤ (√(den κ a x))⁻¹ := by
          unfold vf
          rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
          have hs : 0 < √(den κ a x) := Real.sqrt_pos.2 hd
          have : (√(den κ a x))⁻¹ * den κ a x = √(den κ a x) := by
            rw [inv_mul_eq_div, Real.div_sqrt]
          rw [this]
          exact Real.abs_le_sqrt (vf_bd hκ a α x)
        have hs : 0 < √(den κ a x) := Real.sqrt_pos.2 hd
        have e2 : ‖F x‖ ^ 2 / den κ a x = (‖F x‖ * (√(den κ a x))⁻¹) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, div_eq_mul_inv]
        rw [e2]
        calc 2 * |inner ℝ (F x) (pd F α x)| * |vf κ a α x| ≤ 2 * (‖F x‖ * ‖pd F α x‖) * (√(den κ a x))⁻¹ := by
              gcongr
          _ ≤ (‖F x‖ * (√(den κ a x))⁻¹) ^ 2 + ‖pd F α x‖ ^ 2 := by
              nlinarith [sq_nonneg (‖F x‖ * (√(den κ a x))⁻¹ - ‖pd F α x‖)]
  have ibp : ∀ α, ∫ x, ‖F x‖ ^ 2 * ((den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2) =
      -∫ x, 2 * inner ℝ (F x) (pd F α x) * vf κ a α x := by
    intro α
    have i2 : Integrable fun x => ‖F x‖ ^ 2 * fderiv ℝ (vf κ a α) x (e α) := by
      simp only [vf_div hκ]
      refine (ipd.const_mul 3).mono ?_ (Eventually.of_forall fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine (c.continuous.norm.pow 2).mul (((dc.inv₀ fun x => (dp x).ne')).sub ?_)
        exact Continuous.div (by fun_prop) (dc.pow 2) fun x => (pow_pos (dp x) 2).ne'
      · have hd := dp x
        have hb := vf_bd hκ a α x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F x‖ ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 3 * (‖F x‖ ^ 2 / den κ a x))]
        have h3 : |(den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2| ≤ 3 * (den κ a x)⁻¹ := by
          have h4 : 2 * (x α - a α) ^ 2 / den κ a x ^ 2 ≤ 2 * (den κ a x)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have : 2 * (den κ a x)⁻¹ * den κ a x ^ 2 = 2 * den κ a x := by field_simp
            rw [this]; linarith
          have h5 : 0 ≤ 2 * (x α - a α) ^ 2 / den κ a x ^ 2 := by positivity
          have h6 : 0 < (den κ a x)⁻¹ := by positivity
          rw [abs_le]; constructor <;> linarith
        calc ‖F x‖ ^ 2 * |(den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2| ≤ ‖F x‖ ^ 2 * (3 * (den κ a x)⁻¹) := by
              gcongr
          _ = 3 * (‖F x‖ ^ 2 / den κ a x) := by rw [div_eq_mul_inv]; ring
    have i3 : Integrable fun x => ‖F x‖ ^ 2 * vf κ a α x := by
      refine ((ipd.add i0).const_mul 1).mono ((c.continuous.norm.pow 2).mul (cvf α)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hd := dp x
      simp only [Pi.add_apply, one_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _) (by positivity), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖F x‖ ^ 2)]
      have hv : |vf κ a α x| ≤ (den κ a x)⁻¹ + 1 := by
        unfold vf
        rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
        have h1 : ((den κ a x)⁻¹ + 1) * den κ a x = 1 + den κ a x := by field_simp
        rw [h1]
        have := vf_bd hκ a α x
        nlinarith [sq_abs (x α - a α), sq_nonneg (|x α - a α| - 1), abs_nonneg (x α - a α)]
      calc ‖F x‖ ^ 2 * |vf κ a α x| ≤ ‖F x‖ ^ 2 * ((den κ a x)⁻¹ + 1) := by gcongr
        _ = ‖F x‖ ^ 2 / den κ a x + ‖F x‖ ^ 2 := by rw [div_eq_mul_inv]; ring
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 α) i2 i3
      (fun x _ => (cp.differentiable one_ne_zero) x) (fun x _ => (vf_deriv hκ a α x).differentiableAt)
    simp only [vf_div hκ, dF] at this
    exact this
  refine ⟨ipd, ?_⟩
  have iq : ∀ α, Integrable fun x => ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2) := by
    intro α
    refine ipd.mono ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ((c.continuous.norm.pow 2).mul ?_)
      exact Continuous.div (by fun_prop) (dc.pow 2) fun x => (pow_pos (dp x) 2).ne'
    · have hd := dp x
      have hb := vf_bd hκ a α x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_mul_inv (‖F x‖ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (den κ a x)⁻¹ * den κ a x ^ 2 = den κ a x := by field_simp
      rw [this]; exact hb
  have bd : ∀ α, (∫ x, ‖F x‖ ^ 2 / den κ a x) - 2 * (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) ≤
      (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) / 2 + 2 * ∫ x, ‖pd F α x‖ ^ 2 := by
    intro α
    have e1 : (∫ x, ‖F x‖ ^ 2 / den κ a x) - 2 * (∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2)) =
        ∫ x, ‖F x‖ ^ 2 * ((den κ a x)⁻¹ - 2 * (x α - a α) ^ 2 / den κ a x ^ 2) := by
      rw [← integral_const_mul, ← integral_sub ipd ((iq α).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have i1' := i1 α
    simp only [dF] at i1'
    rw [e1, ibp α, ← integral_neg, ← integral_div, ← integral_const_mul,
      ← integral_add ((iq α).div_const 2) ((id1 α).const_mul 2)]
    refine integral_mono i1'.neg (((iq α).div_const 2).add ((id1 α).const_mul 2)) fun x => ?_
    have hin : |inner ℝ (F x) (pd F α x)| ≤ ‖F x‖ * ‖pd F α x‖ := abs_real_inner_le_norm _ _
    have e2 : (x α - a α) ^ 2 / den κ a x ^ 2 = |vf κ a α x| ^ 2 := by unfold vf; rw [sq_abs, div_pow]
    simp only
    rw [e2]
    have h1 : -(2 * inner ℝ (F x) (pd F α x) * vf κ a α x) ≤ 2 * (‖F x‖ * ‖pd F α x‖) * |vf κ a α x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    refine h1.trans ?_
    nlinarith [sq_nonneg (‖F x‖ * |vf κ a α x| - 2 * ‖pd F α x‖)]
  have sq : ∑ α, ∫ x, ‖F x‖ ^ 2 * ((x α - a α) ^ 2 / den κ a x ^ 2) ≤ ∫ x, ‖F x‖ ^ 2 / den κ a x := by
    rw [← integral_finsetSum _ fun α _ => iq α]
    refine integral_mono (integrable_finsetSum _ fun α _ => iq α) ipd fun x => ?_
    have hd := dp x
    have h := sum_sq_e3 (x - a)
    simp only
    rw [← Finset.mul_sum, ← Finset.sum_div, div_eq_mul_inv (‖F x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h' : ∑ α, (x α - a α) ^ 2 = ‖x - a‖ ^ 2 := by rw [← h]; rfl
    rw [h', div_le_iff₀ (by positivity)]
    have : (den κ a x)⁻¹ * den κ a x ^ 2 = den κ a x := by field_simp
    rw [this]; unfold den; nlinarith [sq_nonneg κ]
  have b0 := bd 0
  have b1 := bd 1
  have b2 := bd 2
  have k0 : kin (pd F) = (∫ x, ‖pd F 0 x‖ ^ 2) + (∫ x, ‖pd F 1 x‖ ^ 2) + ∫ x, ‖pd F 2 x‖ ^ 2 := by
    unfold kin; rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at sq
  rw [k0]
  linarith

/-- Hardy's inequality for `H¹`, with any center -/
theorem hardy {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) ∧ ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 ≤ 4 * kin g := by
  obtain ⟨F, c, m0, m1, ae, n0, n1⟩ := approx h
  have kn : ∀ n, kin (pd (F n)) ≤ kin g := fun n => Finset.sum_le_sum fun α _ => n1 n α
  have hk := kin_nonneg g
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ : ∀ n, 0 < κ n := fun n => by show 0 < 1 / ((n : ℝ) + 1); positivity
  have tκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ne : ∀ᵐ x : E3, x ≠ a := by simp [ae_iff]
  have lim : ∀ᵐ x : E3, Tendsto (fun n => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop
      (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2))) := by
    filter_upwards [ae, ne] with x hx hxa
    refine ENNReal.tendsto_ofReal ?_
    have hr : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    refine Tendsto.div (hx.norm.pow 2) ?_ (by positivity)
    unfold den
    simpa using (tκ.pow 2).const_add (‖x - a‖ ^ 2)
  have meas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) volume := fun n =>
    ((hardy_c1 (c n) (m0 n) (m1 n) (hκ n) a).1.1.aemeasurable).ennreal_ofReal
  have bound : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) ≤ ENNReal.ofReal (4 * kin g) := by
    calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - a‖ ^ 2)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [lim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x‖ ^ 2 / den (κ n) a x)) atTop := lintegral_liminf_le' meas
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (4 * kin g)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          have hh := hardy_c1 (c n) (m0 n) (m1 n) (hκ n) a
          rw [← ofReal_integral_eq_lintegral_ofReal hh.1 (Eventually.of_forall fun x => by
            have := den_pos (hκ n) a x
            simp only [Pi.zero_apply]; positivity)]
          exact ENNReal.ofReal_le_ofReal (hh.2.trans (by linarith [kn n]))
      _ = ENNReal.ofReal (4 * kin g) := by simp
  have mf : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) volume := by
    have h1 : AEMeasurable (fun x => ‖f x‖ ^ 2) volume := (h.1.1.norm.aemeasurable).pow_const 2
    exact (h1.div (by fun_prop : Measurable fun x : E3 => ‖x - a‖ ^ 2).aemeasurable).aestronglyMeasurable
  have nn : 0 ≤ᵐ[volume] fun x => ‖f x‖ ^ 2 / ‖x - a‖ ^ 2 := Eventually.of_forall fun x => by
    simp only [Pi.zero_apply]; positivity
  refine ⟨⟨mf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal nn]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn mf]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) bound

/-- the Coulomb inequality `∫ |f|²/|x-a| ≤ 2 ‖f‖ ‖∇f‖`, in a form with a free parameter -/
theorem coulomb {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (a : E3) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) ∧
      ∀ t : ℝ, 0 < t → ∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ≤ t * (4 * kin g) + (∫ x, ‖f x‖ ^ 2) / (4 * t) := by
  obtain ⟨i2, b2⟩ := hardy h a
  have i0 := sq_int h.1
  have pt : ∀ t : ℝ, 0 < t → ∀ x : E3, ‖f x‖ ^ 2 / ‖x - a‖ ≤ t * (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + ‖f x‖ ^ 2 / (4 * t) := by
    intro t ht x
    by_cases hx : ‖x - a‖ = 0
    · rw [hx]; simp; positivity
    · have hr : 0 < ‖x - a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      have : ‖x - a‖⁻¹ ≤ t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹ := by
        have h1 : t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹ - ‖x - a‖⁻¹ = (2 * t * ‖x - a‖⁻¹ - 1) ^ 2 * (4 * t)⁻¹ := by
          field_simp; ring
        have h2 : 0 ≤ (2 * t * ‖x - a‖⁻¹ - 1) ^ 2 * (4 * t)⁻¹ := by positivity
        linarith
      calc ‖f x‖ ^ 2 / ‖x - a‖ = ‖f x‖ ^ 2 * ‖x - a‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖f x‖ ^ 2 * (t * (‖x - a‖ ^ 2)⁻¹ + (4 * t)⁻¹) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have mf : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) volume := by
    have h1 : AEMeasurable (fun x => ‖f x‖ ^ 2) volume := (h.1.1.norm.aemeasurable).pow_const 2
    exact (h1.div (by fun_prop : Measurable fun x : E3 => ‖x - a‖).aemeasurable).aestronglyMeasurable
  have i1 : Integrable (fun x => ‖f x‖ ^ 2 / ‖x - a‖) := by
    refine ((i2.const_mul 1).add (i0.div_const (4 * 1))).mono mf (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (pt 1 one_pos x).trans (le_abs_self _)
  refine ⟨i1, fun t ht => ?_⟩
  refine (integral_mono i1 ((i2.const_mul t).add (i0.div_const (4 * t))) (pt t ht)).trans ?_
  have : ∫ x, (t * (‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + ‖f x‖ ^ 2 / (4 * t)) =
      t * (∫ x, ‖f x‖ ^ 2 / ‖x - a‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) / (4 * t) := by
    rw [integral_add (i2.const_mul t) (i0.div_const _), integral_const_mul, integral_div]
  rw [show (∫ x, ((fun x => t * (‖f x‖ ^ 2 / ‖x - a‖ ^ 2)) + fun x => ‖f x‖ ^ 2 / (4 * t)) x) = _ from this]
  have := mul_le_mul_of_nonneg_left b2 ht.le
  linarith
end HE
#print axioms HE.hardy
#print axioms HE.coulomb
