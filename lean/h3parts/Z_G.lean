import Z_F
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

lemma co_le (ω : sphere (0 : E3) 1) (i : Fin 3) : ‖((ω.1 i : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le ω.1 i).trans (le_of_eq (sph_norm ω))

lemma sg_const (B : ℝ) : Integrable (fun _ : sphere (0 : E3) 1 => B) sg := integrable_const B

/-- passage to the limit on the sphere under a uniform bound -/
lemma sph_lim {F : ℕ → E3 → ℂ} {f : E3 → ℂ} {B : ℝ} (cF : ∀ n, Continuous (F n)) (hB : ∀ n, ∀ x : E3, ‖x‖ = 1 → ‖F n x‖ ≤ B)
    (h : ∀ x : E3, ‖x‖ = 1 → Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => nq (F n)) atTop (𝓝 (nq f)) ∧
      ∀ Y : E3 → ℂ, Continuous Y → Tendsto (fun n => ip Y (F n)) atTop (𝓝 (ip Y f)) := by
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2) (fun n => (sg_int' ((cF n).norm.pow 2)).1) (sg_const _)
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB n _ (sph_norm ω)) 2
    · exact ((h _ (sph_norm ω)).norm).pow 2
  · intro Y cY
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖Y ω.1‖ * B) (fun n => (ip_int cY (cF n)).1)
      ((sg_int' cY.norm).mul_const B) (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB n _ (sph_norm ω)) (norm_nonneg _)
    · exact (h _ (sph_norm ω)).const_mul _

lemma La_cont (p : Fin 3) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) : Continuous (La p f) := by
  have hx : ∀ i : Fin 3, Continuous fun x : E3 => ((x i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hd : ∀ i : Fin 3, Continuous (pd f i) := fun i => (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hx _).mul (hd _)).sub ((hx _).mul (hd _))

lemma ad_sum {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) : ad f = ∑ p, nq (La p f) := by
  unfold ad nq
  exact integral_finsetSum _ fun p _ => sg_int' ((La_cont p cf).norm.pow 2)

/-- **spectral gap on the sphere for `C¹` functions** -/
theorem gap {L : ℕ} {J : Type} [Fintype J] [DecidableEq J] {Y : J → E3 → ℂ} {la : J → ℝ} (H : Harm L Y la) {u : E3 → ℂ}
    (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) :
    ∑ j, la j * ‖ip (Y j) u‖ ^ 2 + ((L : ℝ) + 1) * (L + 2) * (nq u - ∑ j, ‖ip (Y j) u‖ ^ 2) ≤ ad u := by
  obtain ⟨R0, hR0⟩ := su.isCompact.isBounded.subset_closedBall (0 : E3)
  set R := max R0 1 with hR
  have R1 : 1 ≤ R := le_max_right _ _
  have sR : tsupport u ⊆ closedBall (0 : E3) R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨p, B, h1, h2, h3⟩ := poly_approx (zero_lt_one.trans_le R1) cu sR
  have hin : ∀ x : E3, ‖x‖ = 1 → x ∈ closedBall (0 : E3) R := fun x hx => by
    rw [mem_closedBall_zero_iff, hx]; exact R1
  choose N hN using h1
  have cp : ∀ n, ContDiff ℝ 1 (p n) := fun n => vn_cont (hN n)
  have cY := fun j => (vn_cont (H.mem j)).continuous
  obtain ⟨l1, l2⟩ := sph_lim (f := u) (fun n => (cp n).continuous) (fun n x hx => (h2 n x (hin x hx)).1) fun x hx => (h3 x (hin x hx)).1
  have l3 : ∀ q, Tendsto (fun n => nq (La q (p n))) atTop (𝓝 (nq (La q u))) := by
    intro q
    refine (sph_lim (B := 2 * B) (fun n => La_cont q (cp n)) (fun n x hx => ?_) fun x hx => ?_).1
    · have b1 : ∀ i : Fin 3, ‖((x i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
        rw [Complex.norm_real]; exact (PiLp.norm_apply_le x i).trans (le_of_eq hx)
      have b2 := (h2 n x (hin x hx)).2
      have B0 : 0 ≤ B := (norm_nonneg _).trans (b2 0)
      unfold La Lo
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := mul_le_mul (b1 (![0, 0, 1] q)) (b2 (![1, 2, 2] q)) (norm_nonneg _) zero_le_one
      have e2 := mul_le_mul (b1 (![1, 2, 2] q)) (b2 (![0, 0, 1] q)) (norm_nonneg _) zero_le_one
      linarith
    · exact ((h3 x (hin x hx)).2 _).const_mul _ |>.sub (((h3 x (hin x hx)).2 _).const_mul _)
  have key := fun n => gap_low H (hN n)
  simp only [ad_sum (cp _)] at key
  rw [ad_sum cu]
  refine le_of_tendsto_of_tendsto' ?_ (tendsto_finsetSum _ fun q _ => l3 q) key
  have l4 : ∀ j, Tendsto (fun n => ‖ip (Y j) (p n)‖ ^ 2) atTop (𝓝 (‖ip (Y j) u‖ ^ 2)) := fun j => ((l2 (Y j) (cY j)).norm).pow 2
  exact (tendsto_finsetSum _ fun j _ => (l4 j).const_mul _).add ((l1.sub (tendsto_finsetSum _ fun j _ => l4 j)).const_mul _)

/-- the full gradient on the unit sphere: radial part plus rotational part -/
lemma grad_split (f : E3 → ℂ) {x : E3} (hx : ‖x‖ = 1) :
    ∑ α, ‖pd f α x‖ ^ 2 = ‖∑ α, (x α : ℂ) * pd f α x‖ ^ 2 + ∑ p, ‖La p f x‖ ^ 2 := by
  have n1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  simp only [Fin.sum_univ_three, La, Lo, Matrix.cons_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (-((pd f 0 x).re ^ 2 + (pd f 0 x).im ^ 2 + (pd f 1 x).re ^ 2 + (pd f 1 x).im ^ 2 + (pd f 2 x).re ^ 2 + (pd f 2 x).im ^ 2)) * n1

end HR
#print axioms HR.gap
#print axioms HR.grad_split
