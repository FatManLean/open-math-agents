import X_A
open MeasureTheory Set Filter Topology
open scoped ContDiff
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

lemma e3_sum (t : E3) : t = ∑ α, t α • e α := by
  ext i
  simp [Fin.sum_univ_three, e]
  fin_cases i <;> simp

lemma fderiv_bd {F : E3 → ℂ} (y t : E3) : ‖fderiv ℝ F y t‖ ^ 2 ≤ ‖t‖ ^ 2 * ∑ α, ‖pd F α y‖ ^ 2 := by
  have h1 : fderiv ℝ F y t = ∑ α, (t α : ℝ) • pd F α y := by
    conv_lhs => rw [e3_sum t]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul]
  have h2 : ‖fderiv ℝ F y t‖ ≤ ∑ α, |t α| * ‖pd F α y‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : (∑ α, |t α| * ‖pd F α y‖) ^ 2 ≤ (∑ α, |t α| ^ 2) * ∑ α, ‖pd F α y‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ α, |t α| ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs]
  rw [h4] at h3
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

lemma transl_c1 {F : E3 → ℂ} (c : ContDiff ℝ 1 F) (h1 : ∀ α, MemLp (pd F α) 2) (t : E3) :
    ∫⁻ x, ENNReal.ofReal (‖F (x + t) - F x‖ ^ 2) ≤ ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2) := by
  have cd : Continuous (fderiv ℝ F) := c.continuous_fderiv one_ne_zero
  have cpd : ∀ α, Continuous (pd F α) := fun α => cd.clm_apply continuous_const
  set G : E3 → ℝ := fun y => ‖t‖ ^ 2 * ∑ α, ‖pd F α y‖ ^ 2 with hG
  have cG : Continuous G := by
    refine continuous_const.mul (continuous_finsetSum _ fun α _ => (cpd α).norm.pow 2)
  have G0 : ∀ y, 0 ≤ G y := fun y => by simp only [hG]; positivity
  have id1 : ∀ α, Integrable fun x => ‖pd F α x‖ ^ 2 := fun α => sq_int (h1 α)
  have iG : Integrable G := (integrable_finsetSum _ fun α _ => id1 α).const_mul _
  have eG : ∫ y, G y = ‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2 := by
    simp only [hG]
    rw [integral_const_mul, integral_finsetSum _ fun α _ => id1 α]
  have pt : ∀ x, ‖F (x + t) - F x‖ ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, G (x + s • t) := by
    intro x
    have cl : Continuous fun s : ℝ => fderiv ℝ F (x + s • t) t := (cd.comp (by fun_prop)).clm_apply continuous_const
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (x + s • t)) (fderiv ℝ F (x + s • t) t) s := by
      intro s _
      have h2 : HasDerivAt (fun s : ℝ => x + s • t) t s := by
        simpa using ((hasDerivAt_id s).smul_const t).const_add x
      exact ((c.differentiable one_ne_zero) (x + s • t)).hasFDerivAt.comp_hasDerivAt s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (cl.intervalIntegrable _ _)
    rw [one_smul, zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one] at h3
    have fin : ∀ {H : ℝ → ℝ}, Continuous H → IntegrableOn H (Ioc 0 1) := fun hH =>
      hH.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have j := jensen (μ := volume.restrict (Ioc (0 : ℝ) 1)) (k := fun _ => 1) (h := fun s => ‖fderiv ℝ F (x + s • t) t‖)
      (fun _ => zero_le_one) (by simp) (fin continuous_const) (by simp only [one_mul]; exact fin cl.norm)
      (by simp only [one_mul]; exact fin (cl.norm.pow 2))
    simp only [one_mul] at j
    rw [← h3]
    calc ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ F (x + s • t) t‖ ^ 2
        ≤ (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ F (x + s • t) t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ F (x + s • t) t‖ ^ 2 := j
      _ ≤ _ := setIntegral_mono (fin (cl.norm.pow 2)) (fin (cG.comp (by fun_prop))) fun s => fderiv_bd _ _
  calc ∫⁻ x, ENNReal.ofReal (‖F (x + t) - F x‖ ^ 2)
      ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G (x + s • t)) := by
        refine lintegral_mono fun x => ?_
        have ig : IntegrableOn (fun s : ℝ => G (x + s • t)) (Ioc 0 1) :=
          (cG.comp (by fun_prop : Continuous fun s : ℝ => x + s • t)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall fun s => G0 _)]
        exact ENNReal.ofReal_le_ofReal (pt x)
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (G (x + s • t)) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.measurable_ofReal.comp (cG.comp (by fun_prop : Continuous fun p : E3 × ℝ => p.1 + p.2 • t)).measurable).aemeasurable
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ y, G y) := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_add_right_eq_self (fun y => ENNReal.ofReal (G y)) (s • t),
          ← ofReal_integral_eq_lintegral_ofReal iG (Eventually.of_forall G0)]
    _ = ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖pd F α x‖ ^ 2) := by
        rw [eG]; simp

/-- `H¹` functions move little in `L²` under small translations -/
theorem transl {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (t : E3) :
    ∫⁻ x, ENNReal.ofReal (‖f (x + t) - f x‖ ^ 2) ≤ ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2) := by
  obtain ⟨F, c, m0, m1, ae, n0, n1⟩ := approx h
  have ae' : ∀ᵐ x : E3, Tendsto (fun n => F n (x + t)) atTop (𝓝 (f (x + t))) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae ae
  calc ∫⁻ x, ENNReal.ofReal (‖f (x + t) - f x‖ ^ 2)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖F n (x + t) - F n x‖ ^ 2)) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae, ae'] with x hx hx'
        exact ((ENNReal.tendsto_ofReal ((hx'.sub hx).norm.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖F n (x + t) - F n x‖ ^ 2)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have := (c n).continuous
        exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x => ‖F n (x + t) - F n x‖ ^ 2).measurable
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (‖t‖ ^ 2 * ∑ α, ∫ x, ‖g α x‖ ^ 2)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        refine (transl_c1 (c n) (m1 n) t).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => n1 n α) (by positivity)
    _ = _ := by simp
end HE
#print axioms HE.transl
