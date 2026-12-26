import Z_W
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-- polynomial approximation on the sphere including the rotational derivatives -/
lemma c1_seq {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) :
    ∃ (p : ℕ → E3 → ℂ) (B : ℝ), (∀ n, ∃ N, p n ∈ Vn N) ∧ (∀ n x, ‖x‖ = 1 → ‖p n x‖ ≤ B) ∧
      (∀ x, ‖x‖ = 1 → Tendsto (fun n => p n x) atTop (𝓝 (u x))) ∧ Tendsto (fun n => ad (p n)) atTop (𝓝 (ad u)) := by
  obtain ⟨R0, hR0⟩ := su.isCompact.isBounded.subset_closedBall (0 : E3)
  set R := max R0 1 with hR
  have R1 : 1 ≤ R := le_max_right _ _
  have sR : tsupport u ⊆ closedBall (0 : E3) R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨p, B, h1, h2, h3⟩ := poly_approx (zero_lt_one.trans_le R1) cu sR
  have hin : ∀ x : E3, ‖x‖ = 1 → x ∈ closedBall (0 : E3) R := fun x hx => by
    rw [mem_closedBall_zero_iff, hx]; exact R1
  refine ⟨p, B, h1, fun n x hx => (h2 n x (hin x hx)).1, fun x hx => (h3 x (hin x hx)).1, ?_⟩
  choose N hN using h1
  have cp : ∀ n, ContDiff ℝ 1 (p n) := fun n => vn_cont (hN n)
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
  simp only [ad_sum (cp _)]
  rw [ad_sum cu]
  exact tendsto_finsetSum _ fun q _ => l3 q

lemma nw_lim {g : ℝ → ℝ} (cg : Continuous g) {F : ℕ → E3 → ℂ} {f : E3 → ℂ} {B : ℝ} (cF : ∀ n, Continuous (F n))
    (hB : ∀ n, ∀ x : E3, ‖x‖ = 1 → ‖F n x‖ ≤ B) (h : ∀ x : E3, ‖x‖ = 1 → Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => nw g (F n)) atTop (𝓝 (nw g f)) := by
  have c2 : Continuous fun x : E3 => g (x 2) := cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine tendsto_integral_of_dominated_convergence (fun ω => |g (ω.1 2)| * B ^ 2) (fun n => (nw_int cg (cF n)).1) ((sg_int' c2.abs).mul_const _)
    (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖F n ω.1‖)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB n _ (sph_norm ω)) 2) (abs_nonneg _)
  · exact (((h _ (sph_norm ω)).norm).pow 2).const_mul _

/-- second step: `C¹` functions -/
lemma sph_c1 {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) (q : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) :
    nw (fun z => (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z) f ≤
      θ * ad f + 1 / θ * nw (fun z => (1 - z ^ 2) * (derivative q).eval z ^ 2) f := by
  obtain ⟨p, B, h1, h2, h3, h4⟩ := c1_seq cf sf
  choose N hN using h1
  have cp : ∀ n, Continuous (p n) := fun n => (vn_cont (hN n)).continuous
  have c1 : Continuous fun z : ℝ => (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z :=
    ((continuous_const.sub (continuous_id.pow 2)).mul (Polynomial.continuous _)).sub ((continuous_const.mul continuous_id).mul (Polynomial.continuous _))
  have c2 : Continuous fun z : ℝ => (1 - z ^ 2) * (derivative q).eval z ^ 2 := (continuous_const.sub (continuous_id.pow 2)).mul ((Polynomial.continuous _).pow 2)
  exact le_of_tendsto_of_tendsto' (nw_lim c1 cp h2 h3) ((h4.const_mul θ).add ((nw_lim c2 cp h2 h3).const_mul (1 / θ))) fun n => sph_poly (hN n) q hθ

lemma antider (p : Polynomial ℝ) : ∃ q : Polynomial ℝ, derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [Polynomial.derivative_add, ha, hb]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    exact div_mul_cancel₀ a (by positivity)

/-- a function with two continuous derivatives is approximated together with its derivatives -/
lemma approx_c2 {d1 d2 : ℝ → ℝ} (h : ∀ z ∈ Icc (-1 : ℝ) 1, HasDerivAt d1 (d2 z) z) (c2 : ContinuousOn d2 (Icc (-1) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℝ, ∀ z ∈ Icc (-1 : ℝ) 1, |(derivative (derivative q)).eval z - d2 z| ≤ ε ∧ |(derivative q).eval z - d1 z| ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 d2 c2 ε hε
  obtain ⟨P, hP⟩ := antider p
  obtain ⟨q, hq⟩ := antider (P + Polynomial.C (d1 0 - P.eval 0))
  have dq : derivative (derivative q) = p := by rw [hq, Polynomial.derivative_add, Polynomial.derivative_C, add_zero, hP]
  refine ⟨q, fun z hz => ⟨by rw [dq]; exact (hp z hz).le, ?_⟩⟩
  have conv := convex_Icc (-1 : ℝ) 1
  have hd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun z => (derivative q).eval z - d1 z) (p.eval x - d2 x) (Icc (-1) 1) x := fun x hx => by
    have a := (derivative q).hasDerivAt x
    rw [dq] at a
    exact (a.sub (h x hx)).hasDerivWithinAt
  have m := conv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε) hd (fun x hx => (hp x hx).le) (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hz
  have z0 : (derivative q).eval 0 - d1 0 = 0 := by rw [hq]; simp
  rw [z0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at m
  have : |z| ≤ 1 := abs_le.2 hz
  calc _ ≤ ε * |z| := m
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
    _ = ε := mul_one ε

/-- **Coulomb potential on a sphere**: for every radius `r ≠ s` and `a > 0` -/
theorem sph_coul {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r s a : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) (ha : 0 < a) :
    1 / 2 * nw (fun z => (Leg.R r s z)⁻¹) f ≤ a / 2 * (ad f / r ^ 2) + (1 / (2 * a) + 1 / r) * nq f := by
  set D := Leg.R r s with hD
  have pos : ∀ {z : ℝ}, z ≤ 1 → 0 < r ^ 2 + s ^ 2 - 2 * r * s * z := fun {z} hz => by
    have h1 : 0 < r * s := mul_pos hr hs
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h)]
  have Dp : ∀ {z : ℝ}, z ≤ 1 → 0 < D z := fun hz => Real.sqrt_pos.2 (pos hz)
  have Dq : ∀ {z : ℝ}, z ≤ 1 → D z ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * z := fun hz => Real.sq_sqrt (pos hz).le
  have cD : Continuous D := by rw [hD]; exact Leg.R_cont
  have dD : ∀ {z : ℝ}, z ≤ 1 → HasDerivAt D (-(r * s) / D z) z := fun {z} hz => by
    have h : HasDerivAt (fun z => r ^ 2 + s ^ 2 - 2 * r * s * z) (-(2 * r * s)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
    refine (h.sqrt (pos hz).ne').congr_deriv ?_
    change _ = -(r * s) / Real.sqrt _
    field_simp
  set d1 : ℝ → ℝ := fun z => -(r * s) / D z with hd1
  set d2 : ℝ → ℝ := fun z => -(r * s) ^ 2 / D z ^ 3 with hd2
  have hd : ∀ z ∈ Icc (-1 : ℝ) 1, HasDerivAt d1 (d2 z) z := fun z hz => by
    have p := Dp hz.2
    refine (((hasDerivAt_const z (-(r * s))).div (dD hz.2) p.ne')).congr_deriv ?_
    simp only [hd2]; field_simp; ring
  have cd2 : ContinuousOn d2 (Icc (-1) 1) := continuousOn_const.div (cD.continuousOn.pow 3) fun z hz => pow_ne_zero 3 (Dp hz.2).ne'
  have nq0 := nq_nn f
  have ad0 := ad_nn f
  have cfc := cf.continuous
  have r2 : 0 < r ^ 2 := by positivity
  -- the inequality with an arbitrary error
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → r ^ 2 * nw (fun z => (D z)⁻¹) f - 2 * r * nq f - 3 * ε * nq f ≤ a * ad f + 1 / a * ((r ^ 2 + (2 * (r * s / |r - s|) + 1) * ε) * nq f) := by
    intro ε hε h1
    obtain ⟨q, hq⟩ := approx_c2 hd cd2 hε
    have k := sph_c1 cf sf q ha
    have iv : Integrable (fun ω : sphere (0 : E3) 1 => (D (ω.1 2))⁻¹ * ‖f ω.1‖ ^ 2) sg := by
      have c : Continuous fun ω : sphere (0 : E3) 1 => (D (ω.1 2))⁻¹ * ‖f ω.1‖ ^ 2 := by
        refine Continuous.mul (Continuous.inv₀ ((cD.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).comp continuous_subtype_val) fun ω => ?_)
          (((cfc.comp continuous_subtype_val).norm).pow 2)
        exact (Dp (z_mem (sphn ω)).2).ne'
      exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have inq : Integrable (fun ω : sphere (0 : E3) 1 => ‖f ω.1‖ ^ 2) sg := sg_int' (cfc.norm.pow 2)
    have c1 : Continuous fun z : ℝ => (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z :=
      ((continuous_const.sub (continuous_id.pow 2)).mul (Polynomial.continuous _)).sub ((continuous_const.mul continuous_id).mul (Polynomial.continuous _))
    have c2 : Continuous fun z : ℝ => (1 - z ^ 2) * (derivative q).eval z ^ 2 := (continuous_const.sub (continuous_id.pow 2)).mul ((Polynomial.continuous _).pow 2)
    -- lower bound of the left side
    have lo : r ^ 2 * nw (fun z => (D z)⁻¹) f - 2 * r * nq f - 3 * ε * nq f ≤
        nw (fun z => (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z) f := by
      have e : r ^ 2 * nw (fun z => (D z)⁻¹) f - 2 * r * nq f - 3 * ε * nq f =
          ∫ ω : sphere (0 : E3) 1, (r ^ 2 * ((D (ω.1 2))⁻¹ * ‖f ω.1‖ ^ 2) - 2 * r * ‖f ω.1‖ ^ 2 - 3 * ε * ‖f ω.1‖ ^ 2) ∂sg := by
        rw [integral_sub ((iv.const_mul _).sub (inq.const_mul _)) (inq.const_mul _), integral_sub (iv.const_mul _) (inq.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]; rfl
      rw [e]
      refine integral_mono (((iv.const_mul _).sub (inq.const_mul _)).sub (inq.const_mul _)) (nw_int c1 cfc) fun ω => ?_
      have hz := z_mem (sphn ω)
      set z := ω.1 2
      have p := Dp hz.2; have p2 := Dq hz.2
      obtain ⟨q2, q1⟩ := hq z hz
      have w0 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have w1 : 1 - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
      have az : |z| ≤ 1 := abs_le.2 hz
      -- exact inequality
      have ex : r ^ 2 * (D z)⁻¹ - 2 * r ≤ (1 - z ^ 2) * d2 z - 2 * z * d1 z := by
        simp only [hd1, hd2]
        have b : (r - s * z) ^ 2 ≤ D z ^ 2 := by rw [p2]; nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) w0]
        have b1 : r - s * z ≤ D z := (abs_le_of_sq_le_sq' b p.le).2
        have e1 : (1 - z ^ 2) * (-(r * s) ^ 2 / D z ^ 3) - 2 * z * (-(r * s) / D z) - (r ^ 2 * (D z)⁻¹ - 2 * r) =
            2 * r * (D z - (r - s * z)) / D z + r ^ 2 * (r - s * z) ^ 2 / D z ^ 3 := by
          have : s ^ 2 * (1 - z ^ 2) = D z ^ 2 - (r - s * z) ^ 2 := by rw [p2]; ring
          field_simp
          linear_combination (-r ^ 2) * this
        have e2 : 0 ≤ 2 * r * (D z - (r - s * z)) / D z + r ^ 2 * (r - s * z) ^ 2 / D z ^ 3 :=
          add_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 b1)) p.le) (by positivity)
        linarith
      have er : (1 - z ^ 2) * d2 z - 2 * z * d1 z - 3 * ε ≤ (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z := by
        have a1 := abs_le.1 q2; have a2 := abs_le.1 q1
        have t1 : (1 - z ^ 2) * (d2 z - (derivative (derivative q)).eval z) ≤ 1 * ε := mul_le_mul w1 (by linarith) (by
          by_contra hh; push_neg at hh; nlinarith) (by norm_num) |>.trans le_rfl
        have t2 : |2 * z * ((derivative q).eval z - d1 z)| ≤ 2 * ε := by
          rw [abs_mul, abs_mul, abs_two]
          have := mul_le_mul az q1 (abs_nonneg _) zero_le_one
          linarith
        have t3 := (abs_le.1 t2).2
        nlinarith
      have n0 : 0 ≤ ‖f ω.1‖ ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right (by linarith : r ^ 2 * (D z)⁻¹ - 2 * r - 3 * ε ≤ (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z) n0
      calc _ = (r ^ 2 * (D z)⁻¹ - 2 * r - 3 * ε) * ‖f ω.1‖ ^ 2 := by ring
        _ ≤ _ := this
    -- upper bound of the last term
    have up : nw (fun z => (1 - z ^ 2) * (derivative q).eval z ^ 2) f ≤ (r ^ 2 + (2 * (r * s / |r - s|) + 1) * ε) * nq f := by
      have e : (r ^ 2 + (2 * (r * s / |r - s|) + 1) * ε) * nq f = ∫ ω : sphere (0 : E3) 1, (r ^ 2 + (2 * (r * s / |r - s|) + 1) * ε) * ‖f ω.1‖ ^ 2 ∂sg := by
        rw [integral_const_mul]; rfl
      rw [e]
      refine integral_mono (nw_int c2 cfc) (inq.const_mul _) fun ω => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hz := z_mem (sphn ω)
      set z := ω.1 2
      have p := Dp hz.2; have p2 := Dq hz.2
      obtain ⟨_, q1⟩ := hq z hz
      have w0 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have w1 : 1 - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
      have dl : |r - s| ≤ D z := by
        have : |r - s| ^ 2 ≤ D z ^ 2 := by rw [sq_abs, p2]; nlinarith [mul_nonneg (mul_pos hr hs).le (sub_nonneg.2 hz.2)]
        exact abs_le_of_sq_le_sq' this p.le |>.2 |> fun h => (le_abs_self _).trans (by rw [abs_abs]; exact h)
      have rs : 0 < |r - s| := abs_pos.2 (sub_ne_zero.2 h)
      have d1b : |d1 z| ≤ r * s / |r - s| := by
        simp only [hd1]
        rw [abs_div, abs_neg, abs_of_pos (mul_pos hr hs), abs_of_pos p]
        exact div_le_div_of_nonneg_left (mul_pos hr hs).le rs dl
      have d1s : (1 - z ^ 2) * d1 z ^ 2 ≤ r ^ 2 := by
        simp only [hd1]
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), p2]
        nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (r - s * z))]
      have sq : (derivative q).eval z ^ 2 ≤ d1 z ^ 2 + (2 * (r * s / |r - s|) + 1) * ε := by
        set t := (derivative q).eval z - d1 z
        have : (derivative q).eval z = d1 z + t := by simp [t]
        rw [this]
        have t1 : |t| ≤ ε := q1
        have t2 : 2 * d1 z * t ≤ 2 * (r * s / |r - s|) * ε := by
          have := (le_abs_self (2 * d1 z * t))
          rw [abs_mul, abs_mul, abs_two] at this
          have := mul_le_mul d1b t1 (abs_nonneg _) (by positivity)
          linarith
        have t3 : t ^ 2 ≤ 1 * ε := by
          rw [← sq_abs, pow_two]
          exact mul_le_mul (t1.trans h1) t1 (abs_nonneg _) zero_le_one
        nlinarith
      have ce : 0 ≤ (2 * (r * s / |r - s|) + 1) * ε := by positivity
      nlinarith [mul_le_mul_of_nonneg_left sq w0]
    have := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 1 / a)
    linarith
  -- let the error tend to zero
  have lim : r ^ 2 * nw (fun z => (D z)⁻¹) f - 2 * r * nq f ≤ a * ad f + 1 / a * (r ^ 2 * nq f) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set C := 3 * nq f + 1 / a * ((2 * (r * s / |r - s|) + 1) * nq f) + 1 with hC
    have Cp : 0 < C := by positivity
    have k := key (min 1 (δ / C)) (lt_min one_pos (div_pos hδ Cp)) (min_le_left _ _)
    have m : min 1 (δ / C) ≤ δ / C := min_le_right _ _
    have m0 : 0 ≤ min 1 (δ / C) := le_min zero_le_one (div_pos hδ Cp).le
    have e : (3 * nq f + 1 / a * ((2 * (r * s / |r - s|) + 1) * nq f)) * min 1 (δ / C) ≤ δ := by
      calc _ ≤ C * min 1 (δ / C) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) m0
        _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_left m Cp.le
        _ = δ := mul_div_cancel₀ δ Cp.ne'
    have : 1 / a * ((r ^ 2 + (2 * (r * s / |r - s|) + 1) * min 1 (δ / C)) * nq f) =
        1 / a * (r ^ 2 * nq f) + 1 / a * ((2 * (r * s / |r - s|) + 1) * nq f) * min 1 (δ / C) := by ring
    rw [this] at k
    linarith
  have fin : nw (fun z => (D z)⁻¹) f ≤ (a * ad f + 1 / a * (r ^ 2 * nq f) + 2 * r * nq f) / r ^ 2 := by
    rw [le_div_iff₀ r2]; linarith
  calc 1 / 2 * nw (fun z => (D z)⁻¹) f ≤ 1 / 2 * ((a * ad f + 1 / a * (r ^ 2 * nq f) + 2 * r * nq f) / r ^ 2) := by linarith
    _ = _ := by field_simp

end HR

#print axioms HR.sph_coul
