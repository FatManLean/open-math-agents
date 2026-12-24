import Mathlib
open MeasureTheory Set Real

namespace HF
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def IsWeakGradient (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  ∀ ψ : E3 → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ α : Fin 3,
    (∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) = -(∫ x, g α x * ψ x)

/-- weak gradient of a real Lipschitz function from its line derivatives -/
lemma weak_of_lipschitz {f : E3 → ℝ} {C : NNReal} (hf : LipschitzWith C f) (g : Fin 3 → E3 → ℝ)
    (hg : ∀ α, ∀ᵐ x : E3, HasLineDerivAt ℝ f (g α x) x (EuclideanSpace.single α 1)) :
    IsWeakGradient (fun x => (f x : ℂ)) (fun α x => (g α x : ℂ)) := by
  intro ψ hψ hc α
  set v : E3 := EuclideanSpace.single α 1
  -- real test functions
  have real : ∀ η : E3 → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∫ x, f x * fderiv ℝ η x v = -∫ x, g α x * η x := by
    intro η hη hcη
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcη hη one_ne_zero
    have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hf hD hcη v
    have e1 : ∫ x, lineDeriv ℝ f x v * η x = ∫ x, g α x * η x := by
      refine integral_congr_ae ?_
      filter_upwards [hg α] with x hx
      rw [hx.lineDeriv]
    have e2 : ∫ x, lineDeriv ℝ η x (-v) * f x = -∫ x, f x * fderiv ℝ η x v := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have := ((hη.differentiable one_ne_zero) x).lineDeriv_eq_fderiv (v := -v)
      simp only
      rw [this, map_neg]
      ring
    rw [e1, e2] at h
    linarith
  have hre : ContDiff ℝ 1 (fun x => (ψ x).re) := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ 1 (fun x => (ψ x).im) := Complex.imCLM.contDiff.comp hψ
  have hcre : HasCompactSupport (fun x => (ψ x).re) := hc.comp_left (g := Complex.re) rfl
  have hcim : HasCompactSupport (fun x => (ψ x).im) := hc.comp_left (g := Complex.im) rfl
  have dre : ∀ x, fderiv ℝ (fun x => (ψ x).re) x v = (fderiv ℝ ψ x v).re := by
    intro x
    have := (Complex.reCLM.hasFDerivAt.comp x ((hψ.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x => (ψ x).re) x = Complex.reCLM.comp (fderiv ℝ ψ x) := this
    rw [h2]; rfl
  have dim : ∀ x, fderiv ℝ (fun x => (ψ x).im) x v = (fderiv ℝ ψ x v).im := by
    intro x
    have := (Complex.imCLM.hasFDerivAt.comp x ((hψ.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x => (ψ x).im) x = Complex.imCLM.comp (fderiv ℝ ψ x) := this
    rw [h2]; rfl
  have Rre := real _ hre hcre
  have Rim := real _ him hcim
  simp only [dre] at Rre
  simp only [dim] at Rim
  -- integrability of the two complex integrands
  have cont' : Continuous fun x => fderiv ℝ ψ x v := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sup' : HasCompactSupport fun x => fderiv ℝ ψ x v := by
    refine (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L v) rfl
  have I1 : Integrable fun x => (f x : ℂ) * fderiv ℝ ψ x v :=
    ((Complex.continuous_ofReal.comp hf.continuous).mul cont').integrable_of_hasCompactSupport sup'.mul_left
  have gint : ∀ η : E3 → ℝ, Continuous η → HasCompactSupport η → Integrable fun x => g α x * η x := by
    intro η hη hcη
    have h1 : Integrable fun x => lineDeriv ℝ f x v * η x := by
      have hb : ∀ x, ‖lineDeriv ℝ f x v‖ ≤ C * ‖v‖ := fun x => norm_lineDeriv_le_of_lipschitz ℝ hf
      refine (hη.integrable_of_hasCompactSupport hcη).bdd_mul (c := C * ‖v‖) ?_ (Filter.Eventually.of_forall hb)
      exact (measurable_lineDeriv hf.continuous).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [hg α] with x hx
    rw [hx.lineDeriv]
  have I2 : Integrable fun x => (g α x : ℂ) * ψ x := by
    have a := (gint _ hre.continuous hcre).ofReal (𝕜 := ℂ)
    have b := ((gint _ him.continuous hcim).ofReal (𝕜 := ℂ)).mul_const Complex.I
    refine (a.add b).congr (Filter.Eventually.of_forall fun x => ?_)
    show ((g α x * (ψ x).re : ℝ) : ℂ) + ((g α x * (ψ x).im : ℝ) : ℂ) * Complex.I = (g α x : ℂ) * ψ x
    push_cast
    linear_combination (g α x : ℂ) * Complex.re_add_im (ψ x)
  apply Complex.ext
  · have h1 : (∫ x, (f x : ℂ) * fderiv ℝ ψ x v).re = ∫ x, f x * (fderiv ℝ ψ x v).re := by
      have := (Complex.reCLM.integral_comp_comm I1)
      simp only [Complex.reCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    have h2 : (∫ x, (g α x : ℂ) * ψ x).re = ∫ x, g α x * (ψ x).re := by
      have := (Complex.reCLM.integral_comp_comm I2)
      simp only [Complex.reCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    rw [Complex.neg_re, h1, h2, Rre]
  · have h1 : (∫ x, (f x : ℂ) * fderiv ℝ ψ x v).im = ∫ x, f x * (fderiv ℝ ψ x v).im := by
      have := (Complex.imCLM.integral_comp_comm I1)
      simp only [Complex.imCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    have h2 : (∫ x, (g α x : ℂ) * ψ x).im = ∫ x, g α x * (ψ x).im := by
      have := (Complex.imCLM.integral_comp_comm I2)
      simp only [Complex.imCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    rw [Complex.neg_im, h1, h2, Rim]

/-- multiplication of a weakly differentiable function by a coordinate -/
lemma weak_mul_coord {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsWeakGradient f g)
    (hf : LocallyIntegrable f) (hg : ∀ α, LocallyIntegrable (g α)) (m : Fin 3) :
    IsWeakGradient (fun x => (x m : ℂ) * f x)
      (fun α x => (if α = m then f x else 0) + (x m : ℂ) * g α x) := by
  intro ψ hψ hc α
  set v : E3 := EuclideanSpace.single α 1
  have hcoord : ContDiff ℝ 1 (fun x : E3 => ((x m : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff)
  have hψ' : ContDiff ℝ 1 (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) := hcoord.mul hψ
  have hc' : HasCompactSupport (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) := hc.mul_left
  have key : ∫ x, f x * fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x v =
      -∫ x, g α x * (((x m : ℝ) : ℂ) * ψ x) := h _ hψ' hc' α
  have dv : ∀ x, fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x v =
      (x m : ℂ) * fderiv ℝ ψ x v + (if α = m then ψ x else 0) := by
    intro x
    have h1 : HasFDerivAt (fun x : E3 => ((x m : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) m)) x :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) m : E3 →L[ℝ] ℝ)).hasFDerivAt
    have h2 := h1.mul ((hψ.differentiable one_ne_zero) x).hasFDerivAt
    have h3 : fderiv ℝ (fun x : E3 => ((x m : ℝ) : ℂ) * ψ x) x = _ := h2.fderiv
    rw [h3]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    congr 1
    by_cases ham : α = m
    · subst ham; simp [v]
    · simp [v, ham, Ne.symm ham]
  simp only [dv] at key
  have contψ' : Continuous fun x => fderiv ℝ ψ x v := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sup' : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L v) rfl
  have J1 : Integrable fun x => f x * ((x m : ℂ) * fderiv ℝ ψ x v) := by
    have := hf.integrable_smul_right_of_hasCompactSupport (g := fun x => (x m : ℂ) * fderiv ℝ ψ x v)
      (hcoord.continuous.mul contψ') sup'.mul_left
    simpa [smul_eq_mul] using this
  have J2 : Integrable fun x => f x * (if α = m then ψ x else 0) := by
    by_cases ham : α = m
    · simp only [ham, if_true]
      have := hf.integrable_smul_right_of_hasCompactSupport (g := ψ) hψ.continuous hc
      simpa [smul_eq_mul] using this
    · simp [ham]
  have J3 : Integrable fun x => g α x * ((x m : ℂ) * ψ x) := by
    have := (hg α).integrable_smul_right_of_hasCompactSupport (g := fun x => (x m : ℂ) * ψ x)
      (hcoord.continuous.mul hψ.continuous) hc'
    simpa [smul_eq_mul] using this
  have e1 : ∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v + (if α = m then ψ x else 0)) =
      (∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v)) + ∫ x, f x * (if α = m then ψ x else 0) := by
    rw [← integral_add J1 J2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x, ((if α = m then f x else 0) + (x m : ℂ) * g α x) * ψ x =
      (∫ x, f x * (if α = m then ψ x else 0)) + ∫ x, g α x * ((x m : ℂ) * ψ x) := by
    rw [← integral_add J2 J3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases ham : α = m <;> simp [ham] <;> ring
  have e3 : ∫ x, (x m : ℂ) * f x * fderiv ℝ ψ x v = ∫ x, f x * ((x m : ℂ) * fderiv ℝ ψ x v) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [e3, e2]
  rw [e1] at key
  linear_combination key
end HF
