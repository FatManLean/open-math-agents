import Z_U
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### multiplication by a function of the third coordinate -/

/-- the function `g(x₂)` -/
noncomputable def gz (g : ℝ → ℝ) (x : E3) : ℂ := ((g (x 2) : ℝ) : ℂ)

lemma z_mem {x : E3} (hx : ‖x‖ = 1) : x 2 ∈ Icc (-1 : ℝ) 1 := by
  have h : ‖x 2‖ ≤ ‖x‖ := EuclideanSpace.norm_apply_le x 2 |>.trans_eq rfl
  rw [hx, Real.norm_eq_abs] at h
  exact abs_le.1 h

/-- a continuous function on `[-1,1]` is a uniform limit of polynomials -/
lemma approx_poly {g : ℝ → ℝ} (cg : ContinuousOn g (Icc (-1) 1)) (n : ℕ) : ∃ p : Polynomial ℝ, ∀ z ∈ Icc (-1 : ℝ) 1, |p.eval z - g z| < 1 / (n + 1) :=
  exists_polynomial_near_of_continuousOn (-1) 1 g cg _ (by positivity)

/-- integral over the sphere of `g(x₂)` -/
theorem int_gz {g : ℝ → ℝ} (cg : Continuous g) : ∫ ω, gz g ω.1 ∂sg = ((2 * Real.pi * ∫ z in (-1 : ℝ)..1, g z : ℝ) : ℂ) := by
  choose p hp using approx_poly cg.continuousOn
  have l1 : Tendsto (fun n => ∫ ω, zp (p n) ω.1 ∂sg) atTop (𝓝 (∫ ω, gz g ω.1 ∂sg)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.continuousOn (s := Icc (-1 : ℝ) 1))
    refine tendsto_integral_of_dominated_convergence (fun _ => B + 1) (fun n => ((vn_cont (zp_mem (p n))).continuous.comp continuous_subtype_val).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have a := hp n _ (z_mem (sphn ω)); have b := hB _ (z_mem (sphn ω))
      have c : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [zp, Complex.norm_real, Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at b
      have := abs_sub_abs_le_abs_sub ((p n).eval (ω.1 2)) (g (ω.1 2))
      linarith
    · refine (Complex.continuous_ofReal.tendsto _).comp ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hp n _ (z_mem (sphn ω))).le
  have l2 : Tendsto (fun n => ((2 * Real.pi * Leg.I (p n) : ℝ) : ℂ)) atTop (𝓝 ((2 * Real.pi * ∫ z in (-1 : ℝ)..1, g z : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have b : ∀ n : ℕ, ‖Leg.I (p n) - ∫ z in (-1 : ℝ)..1, g z‖ ≤ 1 / (n + 1) * 2 := fun n => by
      rw [Leg.I, ← intervalIntegral.integral_sub ((p n).continuous.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / ((n : ℝ) + 1)) fun z hz => ?_).trans (by norm_num)
      rw [uIoc_of_le (by norm_num)] at hz
      exact (hp n z (Ioc_subset_Icc_self hz)).le
    refine squeeze_zero (fun _ => norm_nonneg _) b ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 2
  simp only [int_zp] at l1
  exact tendsto_nhds_unique l1 l2

/-! ### the low-high coupling -/

/-- `∫ |f|²` form of Cauchy-Schwarz on the sphere -/
lemma cs_sph {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) : ‖ip f g‖ ^ 2 ≤ nq f * nq g := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (tl f cf) (tl g cg)
  rw [tl_inner] at h
  have n1 : ∀ {h : E3 → ℂ} (ch : Continuous h), ‖tl h ch‖ ^ 2 = nq h := fun {h} ch => by
    have a := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tl h ch)
    rw [tl_inner, ip_self] at a
    exact_mod_cast a.symm
  calc ‖ip f g‖ ^ 2 ≤ (‖tl f cf‖ * ‖tl g cg‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = nq f * nq g := by rw [mul_pow, n1, n1]

lemma nq_gz_mul {g : ℝ → ℝ} (cg : Continuous g) {L : ℕ} (j : Jx L) :
    nq (gz g * Yx L j) ≤ (2 * j.1.1 + 1) / 2 * ∫ z in (-1 : ℝ)..1, g z ^ 2 := by
  have cY := (vn_cont ((harm L).mem j)).continuous
  have cz : Continuous (gz g) := Complex.continuous_ofReal.comp (cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have c2 : Continuous fun z => g z ^ 2 := cg.pow 2
  have e := int_gz c2
  have e' : ∫ ω : sphere (0 : E3) 1, g (ω.1 2) ^ 2 ∂sg = 2 * Real.pi * ∫ z in (-1 : ℝ)..1, g z ^ 2 := by
    have : ∫ ω, gz (fun z => g z ^ 2) ω.1 ∂sg = ((∫ ω : sphere (0 : E3) 1, g (ω.1 2) ^ 2 ∂sg : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; rfl
    rw [this] at e; exact_mod_cast e
  have i1 : Integrable (fun ω : sphere (0 : E3) 1 => ‖(gz g * Yx L j) ω.1‖ ^ 2) sg :=
    (((((cz.mul cY).comp continuous_subtype_val).norm).pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun ω : sphere (0 : E3) 1 => (2 * j.1.1 + 1 : ℝ) / (4 * Real.pi) * g (ω.1 2) ^ 2) sg :=
    ((continuous_const.mul (((cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).pow 2).comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc nq (gz g * Yx L j) ≤ ∫ ω : sphere (0 : E3) 1, (2 * j.1.1 + 1 : ℝ) / (4 * Real.pi) * g (ω.1 2) ^ 2 ∂sg := by
        refine integral_mono i1 i2 fun ω => ?_
        have s := Yx_sup L j (sphn ω)
        simp only [Pi.mul_apply, norm_mul, mul_pow, gz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right s (sq_nonneg _)
    _ = (2 * j.1.1 + 1) / 2 * ∫ z in (-1 : ℝ)..1, g z ^ 2 := by
        rw [integral_const_mul, e']
        have := Real.pi_ne_zero
        field_simp; ring

/-- the coupling of a harmonic to the high degrees: any polynomial of degree at most `L - l` may be subtracted -/
theorem couple {g : ℝ → ℝ} (cg : Continuous g) {L : ℕ} (j : Jx L) {q : Polynomial ℝ} (hq : q.natDegree + j.1.1 ≤ L) {h : E3 → ℂ} (ch : Continuous h)
    (o : ∀ k ∈ Vn L, ip k h = 0) :
    ‖ip (gz g * Yx L j) h‖ ^ 2 ≤ ((2 * j.1.1 + 1) / 2 * ∫ z in (-1 : ℝ)..1, (g z - q.eval z) ^ 2) * nq h := by
  have cY := (vn_cont ((harm L).mem j)).continuous
  have cz : ∀ {g : ℝ → ℝ}, Continuous g → Continuous (gz g) := fun cg =>
    Complex.continuous_ofReal.comp (cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have cd : Continuous fun z => g z - q.eval z := cg.sub q.continuous
  have mq : zp q * Yx L j ∈ Vn L := vn_mono hq (vn_mul (zp_mem q) (Yx_mem L j))
  have cq := (vn_cont mq).continuous
  have e : gz g * Yx L j = gz (fun z => g z - q.eval z) * Yx L j + zp q * Yx L j := by
    funext x; simp only [Pi.add_apply, Pi.mul_apply, gz, zp]; push_cast; ring
  rw [e, ip_add_l ch ((cz cd).mul cY) cq, o _ mq, add_zero]
  exact (cs_sph ((cz cd).mul cY) ch).trans (mul_le_mul_of_nonneg_right (nq_gz_mul cd j) (nq_nn h))

/-- best polynomial approximation in terms of Legendre coefficients -/
lemma leg_defect {g : ℝ → ℝ} (cg : Continuous g) (N : ℕ) :
    ∫ z in (-1 : ℝ)..1, (g z - (∑ k ∈ Finset.range N, Polynomial.C ((2 * k + 1) / 2 * ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z) * Leg.P k).eval z) ^ 2 =
      (∫ z in (-1 : ℝ)..1, g z ^ 2) - ∑ k ∈ Finset.range N, (2 * k + 1) / 2 * (∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z) ^ 2 := by
  have ip : ∀ q : Polynomial ℝ, IntervalIntegrable (fun z => q.eval z) volume (-1) 1 := fun q => q.continuous.intervalIntegrable _ _
  induction N with
  | zero => simp
  | succ N ih =>
    set m : ℕ → ℝ := fun k => ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z with hm
    set S : Polynomial ℝ := ∑ k ∈ Finset.range N, Polynomial.C ((2 * k + 1) / 2 * m k) * Leg.P k with hS
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← sub_sub, ← ih]
    have o : ∫ z in (-1 : ℝ)..1, S.eval z * (Leg.P N).eval z = 0 := by
      have : ∫ z in (-1 : ℝ)..1, S.eval z * (Leg.P N).eval z = Leg.I (S * Leg.P N) := by simp only [Leg.I, Polynomial.eval_mul]
      rw [this, hS, Finset.sum_mul]
      have ad : ∀ s : Finset ℕ, (∀ k ∈ s, k ≠ N) → Leg.I (∑ k ∈ s, Polynomial.C ((2 * k + 1) / 2 * m k) * Leg.P k * Leg.P N) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp [Leg.I]
        | insert a s ha ih2 =>
          intro h
          rw [Finset.sum_insert ha, Leg.I_add, ih2 fun k hk => h k (Finset.mem_insert_of_mem hk), mul_assoc, Leg.I_C,
            Leg.orth (h a (Finset.mem_insert_self a s))]; simp
      exact ad _ fun k hk => (Finset.mem_range.1 hk).ne
    have nn : ∫ z in (-1 : ℝ)..1, (Leg.P N).eval z ^ 2 = 2 / (2 * N + 1) := by
      rw [← Leg.nrm N]; simp only [Leg.I, Polynomial.eval_mul, sq]
    set c : ℝ := (2 * N + 1) / 2 * m N with hc
    have cS := S.continuous; have cP := (Leg.P N).continuous
    have i1 : IntervalIntegrable (fun z => (g z - S.eval z) ^ 2) volume (-1) 1 := ((cg.sub cS).pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => (Leg.P N).eval z * g z) volume (-1) 1 := (cP.mul cg).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun z => S.eval z * (Leg.P N).eval z) volume (-1) 1 := (cS.mul cP).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun z => (Leg.P N).eval z ^ 2) volume (-1) 1 := (cP.pow 2).intervalIntegrable _ _
    have e : ∀ z, (g z - (S + Polynomial.C c * Leg.P N).eval z) ^ 2 =
        (g z - S.eval z) ^ 2 - 2 * c * ((Leg.P N).eval z * g z) + 2 * c * (S.eval z * (Leg.P N).eval z) + c ^ 2 * (Leg.P N).eval z ^ 2 := fun z => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    simp only [e]
    rw [intervalIntegral.integral_add ((i1.sub (i2.const_mul _)).add (i3.const_mul _)) (i4.const_mul _),
      intervalIntegral.integral_add (i1.sub (i2.const_mul _)) (i3.const_mul _), intervalIntegral.integral_sub i1 (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, o, nn]
    change _ - 2 * c * m N + 2 * c * 0 + c ^ 2 * (2 / (2 * N + 1)) = _
    have p : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    rw [hc]; field_simp; ring

end HR

#print axioms HR.int_gz
#print axioms HR.couple
#print axioms HR.leg_defect
