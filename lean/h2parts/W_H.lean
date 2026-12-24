import Mathlib
import W_G
import W_C
import W_D
open MeasureTheory Set Real
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HF

/-! ### Weak gradients of the orbitals -/

lemma exp_lip {z a b : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-z * a) - exp (-z * b)| ≤ z * |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |exp (-z * a) - exp (-z * b)| ≤ z * |a - b| := by
    intro a b ha hab
    have h1 : exp (-z * b) ≤ exp (-z * a) := exp_le_exp.2 (by nlinarith)
    have h2 : exp (-z * a) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg hz ha])
    have h3 : exp (-z * b) = exp (-z * a) * exp (-z * (b - a)) := by rw [← exp_add]; ring_nf
    have h4 := add_one_le_exp (-z * (b - a))
    have h5 : 0 ≤ z * (b - a) := mul_nonneg hz (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h6 : exp (-z * a) - exp (-z * b) = exp (-z * a) * (1 - exp (-z * (b - a))) := by rw [h3]; ring
    rw [h6]
    have h7 : 1 - exp (-z * (b - a)) ≤ z * (b - a) := by linarith
    have h8 : exp (-z * (b - a)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    calc exp (-z * a) * (1 - exp (-z * (b - a))) ≤ 1 * (z * (b - a)) :=
          mul_le_mul h2 h7 (by linarith) zero_le_one
      _ = z * -(a - b) := by ring
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a hb h

lemma ev_lip (A : List T1) (h : PosL A) (h0 : Pow0 A) :
    ∃ C : NNReal, LipschitzWith C (fun x : E3 => ev A ‖x‖) := by
  induction A with
  | nil => exact ⟨0, by simp [ev, LipschitzWith.const']⟩
  | cons a A ih =>
    obtain ⟨C, hC⟩ := ih (pos_tail h) fun b hb => h0 b (by simp [hb])
    have ha : (0 : ℝ) < a.2.2 := by exact_mod_cast h a (by simp)
    have h1 : LipschitzWith (Real.toNNReal (|(a.1 : ℝ)| * a.2.2)) (fun x : E3 => tm a ‖x‖) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      unfold tm
      simp only [h0 a (by simp), pow_zero, one_mul]
      rw [← mul_sub, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (exp_lip ha.le (norm_nonneg x) (norm_nonneg y)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    have e : (fun x : E3 => ev (a :: A) ‖x‖) = fun x : E3 => tm a ‖x‖ + ev A ‖x‖ :=
      funext fun x => ev_cons a A ‖x‖
    exact ⟨_, by rw [e]; exact h1.add hC⟩

lemma norm_line {x : E3} (hx : x ≠ 0) (α : Fin 3) :
    HasLineDerivAt ℝ (fun x : E3 => ‖x‖) (x α / ‖x‖) x (EuclideanSpace.single α 1) := by
  unfold HasLineDerivAt
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : (fun t : ℝ => ‖x + t • (EuclideanSpace.single α 1 : E3)‖) =
      fun t : ℝ => √(‖x‖ ^ 2 + 2 * x α * t + t ^ 2) := by
    funext t
    rw [← sqrt_sq (norm_nonneg (x + t • (EuclideanSpace.single α 1 : E3))), norm_add_sq_real,
      inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, one_mul, Real.norm_eq_abs, sq_abs,
      starRingEnd_apply, star_trivial]
    congr 1; ring
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * x α * t + t ^ 2) (2 * x α) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * x α)).const_add (‖x‖ ^ 2)).add (hasDerivAt_pow 2 (0 : ℝ))
    refine HasDerivAt.congr_deriv this ?_
    simp
  have h2 := h1.sqrt (by simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity)
  refine HasDerivAt.congr_deriv h2 ?_
  rw [show ‖x‖ ^ 2 + 2 * x α * 0 + 0 ^ 2 = ‖x‖ ^ 2 by ring, sqrt_sq hr.le, mul_div_mul_left _ _ two_ne_zero]

lemma ev_line (A : List T1) (h0 : Pow0 A) {x : E3} (hx : x ≠ 0) (α : Fin 3) :
    HasLineDerivAt ℝ (fun x : E3 => ev A ‖x‖) (ev (derL A) ‖x‖ * (x α / ‖x‖)) x (EuclideanSpace.single α 1) := by
  have h1 := norm_line hx α
  unfold HasLineDerivAt at h1 ⊢
  have h2 : HasDerivAt (ev A) (ev (derL A) ‖x + (0 : ℝ) • (EuclideanSpace.single α 1 : E3)‖)
      ‖x + (0 : ℝ) • (EuclideanSpace.single α 1 : E3)‖ := ev_deriv A h0 _
  have h3 := HasDerivAt.comp (0 : ℝ) h2 h1
  refine HasDerivAt.congr_deriv h3 ?_
  simp

lemma ae_ne : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]

lemma comp_le (x : E3) (α : Fin 3) : |x α| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x α
  simpa using this

lemma quot_le (x : E3) (α : Fin 3) : |x α / ‖x‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (comp_le x α) (norm_nonneg _)

lemma meas_quot (A : List T1) (α : Fin 3) : Measurable fun x : E3 => ev A ‖x‖ * (x α / ‖x‖) := by
  have := (ev_cont A).measurable
  exact (this.comp measurable_norm).mul (by fun_prop)

/-- the spherical function `x ↦ ev A ‖x‖` is in `H¹` -/
lemma s_h1 (A : List T1) (h : PosL A) (h0 : Pow0 A) :
    IsH1 (fun x : E3 => ((ev A ‖x‖ : ℝ) : ℂ)) (fun α x => ((ev (derL A) ‖x‖ * (x α / ‖x‖) : ℝ) : ℂ)) := by
  refine ⟨(ev_memLp A h).ofReal, fun α => ?_, ?_⟩
  · refine MemLp.ofReal (K := ℂ) (f := fun x : E3 => ev (derL A) ‖x‖ * (x α / ‖x‖)) ?_
    refine (ev_memLp (derL A) (pos_derL h)).mono (meas_quot _ α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (quot_le x α)
  · obtain ⟨C, hC⟩ := ev_lip A h h0
    exact weak_of_lipschitz hC _ fun α => by
      filter_upwards [ae_ne] with x hx
      exact ev_line A h0 hx α

lemma weak_congr {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (e : ∀ x, f' x = f x)
    (e' : ∀ α x, g' α x = g α x) : IsH1 f' g' := by
  have h1 : f' = f := funext e
  have h2 : g' = g := funext fun α => funext fun x => e' α x
  rw [h1, h2]; exact h

lemma h1_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (c : ℂ) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  refine ⟨h.1.const_mul c, fun α => (h.2.1 α).const_mul c, ?_⟩
  intro ψ hψ hc α
  have := h.2.2 ψ hψ hc α
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, this, mul_neg]

/-- `x ↦ x_m ev A ‖x‖` is in `H¹` -/
lemma p_h1 (A : List T1) (h : PosL A) (h0 : Pow0 A) (m : Fin 3) :
    IsH1 (fun x : E3 => ((x m * ev A ‖x‖ : ℝ) : ℂ))
      (fun α x => (((if α = m then ev A ‖x‖ else 0) + x m * (ev (derL A) ‖x‖ * (x α / ‖x‖)) : ℝ) : ℂ)) := by
  have hs := s_h1 A h h0
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  have b : ∀ (B : List T1), PosL B → ∀ f : E3 → ℝ, Measurable f → (∀ x, |f x| ≤ |ev B ‖x‖|) →
      MemLp (fun x => ‖x‖ * f x) 2 := by
    intro B hB f hf hle
    refine (ev_memLp (shL 1 B) (pos_shL 1 hB)).mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, pow_one, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hle x) (abs_nonneg _)
  have b2 : ∀ (B : List T1), PosL B → ∀ f : E3 → ℝ, Measurable f → (∀ x, |f x| ≤ |ev B ‖x‖|) →
      MemLp (fun x => x m * f x) 2 := by
    intro B hB f hf hle
    refine (b B hB f hf hle).mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_right (comp_le x m) (abs_nonneg _)
  refine ⟨?_, fun α => ?_, ?_⟩
  · exact MemLp.ofReal (K := ℂ) (b2 A h _ hc.measurable fun x => le_rfl)
  · refine MemLp.ofReal (K := ℂ) (f := fun x : E3 => (if α = m then ev A ‖x‖ else 0) +
      x m * (ev (derL A) ‖x‖ * (x α / ‖x‖))) ?_
    refine MemLp.add (f := fun x : E3 => if α = m then ev A ‖x‖ else 0) ?_
      (b2 (derL A) (pos_derL h) _ (meas_quot _ α) fun x => ?_)
    · by_cases ha : α = m
      · simp only [if_pos ha]; exact ev_memLp A h
      · simp only [if_neg ha]; exact MemLp.zero'
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (quot_le x α)
  · have hw := weak_mul_coord hs.2.2 (hs.1.locallyIntegrable one_le_two)
      (fun α => (hs.2.1 α).locallyIntegrable one_le_two) m
    intro ψ hψ hc α
    have := hw ψ hψ hc α
    convert this using 2
    · funext x; push_cast; rfl
    · congr 1; funext x
      by_cases ha : α = m <;> simp [ha]

/-! ### Symmetry of integrals -/

noncomputable def refl (m : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = m then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma refl_apply (m : Fin 3) (x : E3) (i : Fin 3) : refl m x i = if i = m then -x i else x i := by
  unfold refl
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = m <;> simp [h]

noncomputable def perm (m n : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap m n)

lemma perm_apply (m n : Fin 3) (x : E3) : perm m n x m = x n := by
  unfold perm
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

/-- a function odd under `x_m ↦ -x_m` integrates to zero -/
lemma odd_zero (m : Fin 3) (f : E3 → ℝ) (h : ∀ x, f (refl m x) = -f x) : ∫ x, f x = 0 := by
  have h1 := (refl m).measurePreserving.integral_comp (refl m).toHomeomorph.measurableEmbedding f
  simp only [h, integral_neg] at h1
  linarith

lemma sq_sum (x : E3) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_e3, sq_sqrt (by positivity)]; ring

lemma coord_sq (A : List T1) (h : PosL A) (m : Fin 3) :
    Integrable (fun x : E3 => x m ^ 2 * ev A ‖x‖) ∧
      ∫ x : E3, x m ^ 2 * ev A ‖x‖ = 4 * π * (I1 (shL 4 A) / 3 : ℚ) := by
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  obtain ⟨i1, i2⟩ := rad (shL 2 A) (pos_shL 2 h)
  have hint : ∀ m : Fin 3, Integrable (fun x : E3 => x m ^ 2 * ev A ‖x‖) := by
    intro m
    refine i1.mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_pow, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (abs_nonneg _) (comp_le x m) 2
  have eq : ∀ m n : Fin 3, ∫ x : E3, x m ^ 2 * ev A ‖x‖ = ∫ x : E3, x n ^ 2 * ev A ‖x‖ := by
    intro m n
    have h1 := (perm m n).measurePreserving.integral_comp (perm m n).toHomeomorph.measurableEmbedding
      (fun x : E3 => x m ^ 2 * ev A ‖x‖)
    simp only [LinearIsometryEquiv.norm_map, perm_apply] at h1
    exact h1.symm
  refine ⟨hint m, ?_⟩
  have hsum : (∫ x : E3, x 0 ^ 2 * ev A ‖x‖) + (∫ x : E3, x 1 ^ 2 * ev A ‖x‖) + (∫ x : E3, x 2 ^ 2 * ev A ‖x‖) =
      4 * π * I1 (shL 2 (shL 2 A)) := by
    have h01 : Integrable (fun x : E3 => x 0 ^ 2 * ev A ‖x‖ + x 1 ^ 2 * ev A ‖x‖) := (hint 0).add (hint 1)
    rw [← i2, ← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [ev_shL, ← sq_sum x]; ring
  have h4 : shL 2 (shL 2 A) = shL 4 A := by
    unfold shL; rw [List.map_map]; rfl
  rw [eq 1 0, eq 2 0, h4] at hsum
  rw [eq m 0]
  push_cast
  linarith
end HF
#print axioms HF.p_h1
#print axioms HF.coord_sq
