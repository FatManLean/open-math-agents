import Z_V
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### the Coulomb potential on a sphere is bounded by the angular kinetic energy -/

/-- weighted norm -/
noncomputable def nw (g : ℝ → ℝ) (f : E3 → ℂ) : ℝ := ∫ ω : sphere (0 : E3) 1, g (ω.1 2) * ‖f ω.1‖ ^ 2 ∂sg

lemma nw_int {g : ℝ → ℝ} (cg : Continuous g) {f : E3 → ℂ} (cf : Continuous f) : Integrable (fun ω : sphere (0 : E3) 1 => g (ω.1 2) * ‖f ω.1‖ ^ 2) sg :=
  sg_int' ((cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul (cf.norm.pow 2))

/-- first step: polynomials -/
lemma sph_poly {N : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn N) (q : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) :
    nw (fun z => (1 - z ^ 2) * (derivative (derivative q)).eval z - 2 * z * (derivative q).eval z) f ≤
      θ * ad f + 1 / θ * nw (fun z => (1 - z ^ 2) * (derivative q).eval z ^ 2) f := by
  have cf := vn_cont hf
  have mz := zp_mem q; have cz := vn_cont mz
  have m2 := vn_mul (conj_mem hf) hf
  -- integration by parts
  have r : ∑ p, ∫ ω, La p (((fun x => conj (f x)) * f) * La p (zp q)) ω.1 ∂sg = 0 :=
    Finset.sum_eq_zero fun p _ => rot p (vn_mul m2 (La_mem p mz))
  have ii : ∀ p, Integrable (fun ω : sphere (0 : E3) 1 => La p (((fun x => conj (f x)) * f) * La p (zp q)) ω.1) sg := fun p =>
    vn_int (La_mem p (vn_mul m2 (La_mem p mz)))
  rw [← integral_finsetSum _ fun p _ => ii p] at r
  have pt : ∀ ω : sphere (0 : E3) 1, ∑ p, La p (((fun x => conj (f x)) * f) * La p (zp q)) ω.1 =
      ((((1 - ω.1 2 ^ 2) * (derivative (derivative q)).eval (ω.1 2) - 2 * ω.1 2 * (derivative q).eval (ω.1 2)) * ‖f ω.1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * (conj (f ω.1) * La 1 f ω.1).re * (ω.1 0 * (derivative q).eval (ω.1 2)) + 2 * (conj (f ω.1) * La 2 f ω.1).re * (ω.1 1 * (derivative q).eval (ω.1 2)) : ℝ) : ℂ) := by
    intro ω
    have hx := sphn ω
    have nn : conj (f ω.1) * f ω.1 = ((‖f ω.1‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have L := Lam_yf 0 q hx
    have y0 : yf 0 q = zp q := by funext x; simp [yf]
    rw [y0] at L
    have L' : ∑ p, La p (La p (zp q)) ω.1 = (((1 - ω.1 2 ^ 2) * (derivative (derivative q)).eval (ω.1 2) - 2 * ω.1 2 * (derivative q).eval (ω.1 2) : ℝ) : ℂ) := by
      have : ∑ p, La p (La p (zp q)) ω.1 = -Lam (zp q) ω.1 := by unfold Lam; rw [neg_neg]
      rw [this, L, neg_neg]
      simp only [zp, pow_zero, one_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_natCast]
      push_cast; ring
    have e : ∀ p, La p (((fun x => conj (f x)) * f) * La p (zp q)) ω.1 =
        ((‖f ω.1‖ ^ 2 : ℝ) : ℂ) * La p (La p (zp q)) ω.1 + ((2 * (conj (f ω.1) * La p f ω.1).re : ℝ) : ℂ) * La p (zp q) ω.1 := fun p => by
      rw [La_mul p (vn_cont m2) (vn_cont (La_mem p mz)), La_mul p (vn_cont (conj_mem hf)) cf, La_conj p cf]
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [← nn]
      have : ((2 * (conj (f ω.1) * La p f ω.1).re : ℝ) : ℂ) = conj (La p f ω.1) * f ω.1 + conj (f ω.1) * La p f ω.1 := by
        have h := Complex.add_conj (conj (f ω.1) * La p f ω.1)
        rw [map_mul, Complex.conj_conj] at h
        push_cast at h ⊢
        rw [← h]; ring
      rw [this]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, L']
    obtain ⟨z0, z1, z2⟩ := La_zp q ω.1
    rw [Fin.sum_univ_three, z0, z1, z2]
    simp only [xc, zp]
    push_cast; ring
  simp only [pt] at r
  set A : sphere (0 : E3) 1 → ℝ := fun ω => ((1 - ω.1 2 ^ 2) * (derivative (derivative q)).eval (ω.1 2) - 2 * ω.1 2 * (derivative q).eval (ω.1 2)) * ‖f ω.1‖ ^ 2 with hA
  set Bf : sphere (0 : E3) 1 → ℝ := fun ω => 2 * (conj (f ω.1) * La 1 f ω.1).re * (ω.1 0 * (derivative q).eval (ω.1 2)) +
    2 * (conj (f ω.1) * La 2 f ω.1).re * (ω.1 1 * (derivative q).eval (ω.1 2)) with hB
  have hx : ∀ i : Fin 3, Continuous fun x : E3 => x i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have cq : ∀ q : Polynomial ℝ, Continuous fun x : E3 => q.eval (x 2) := fun q => q.continuous.comp (hx 2)
  have iA : Integrable A sg := by
    refine sg_int' (f := fun x => ((1 - x 2 ^ 2) * (derivative (derivative q)).eval (x 2) - 2 * x 2 * (derivative q).eval (x 2)) * ‖f x‖ ^ 2) ?_
    exact ((((continuous_const.sub ((hx 2).pow 2)).mul (cq _)).sub ((continuous_const.mul (hx 2)).mul (cq _))).mul (cf.continuous.norm.pow 2))
  have cL : ∀ p, Continuous (La p f) := fun p => La_cont p cf
  have iB : Integrable Bf sg := by
    refine sg_int' (f := fun x => 2 * (conj (f x) * La 1 f x).re * (x 0 * (derivative q).eval (x 2)) + 2 * (conj (f x) * La 2 f x).re * (x 1 * (derivative q).eval (x 2))) ?_
    have cr : ∀ p, Continuous fun x => (conj (f x) * La p f x).re := fun p => Complex.continuous_re.comp ((Complex.continuous_conj.comp cf.continuous).mul (cL p))
    exact ((continuous_const.mul (cr 1)).mul ((hx 0).mul (cq _))).add ((continuous_const.mul (cr 2)).mul ((hx 1).mul (cq _)))
  have r' : ∫ ω, (A ω + Bf ω) ∂sg = 0 := by
    have : ∫ ω, (((A ω : ℝ) : ℂ) + ((Bf ω : ℝ) : ℂ)) ∂sg = ((∫ ω, (A ω + Bf ω) ∂sg : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun ω => by push_cast; rfl)
    rw [this] at r; exact_mod_cast r
  rw [integral_add iA iB] at r'
  have iad : Integrable (fun ω : sphere (0 : E3) 1 => ∑ p, ‖La p f ω.1‖ ^ 2) sg :=
    sg_int' (f := fun x => ∑ p, ‖La p f x‖ ^ 2) (continuous_finset_sum _ fun p _ => (cL p).norm.pow 2)
  have cw : Continuous fun z : ℝ => (1 - z ^ 2) * (derivative q).eval z ^ 2 := (continuous_const.sub (continuous_id.pow 2)).mul ((derivative q).continuous.pow 2)
  have iw := nw_int cw cf.continuous
  -- pointwise Young inequality
  have yo : ∀ ω : sphere (0 : E3) 1, -Bf ω ≤ θ * ∑ p, ‖La p f ω.1‖ ^ 2 + 1 / θ * ((1 - ω.1 2 ^ 2) * (derivative q).eval (ω.1 2) ^ 2 * ‖f ω.1‖ ^ 2) := by
    intro ω
    have s := sph_sq (sphn ω)
    simp only [xc] at s
    have s' : ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := by exact_mod_cast s
    have b : ∀ p, |(conj (f ω.1) * La p f ω.1).re| ≤ ‖f ω.1‖ * ‖La p f ω.1‖ := fun p => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    set u := ‖f ω.1‖; set v1 := ‖La 1 f ω.1‖; set v2 := ‖La 2 f ω.1‖; set d := (derivative q).eval (ω.1 2)
    have h1 := b 1; have h2 := b 2
    have k1 : -(2 * (conj (f ω.1) * La 1 f ω.1).re * (ω.1 0 * d)) ≤ θ * v1 ^ 2 + 1 / θ * (ω.1 0 ^ 2 * d ^ 2 * u ^ 2) := by
      have a1 : -(2 * (conj (f ω.1) * La 1 f ω.1).re * (ω.1 0 * d)) ≤ 2 * (u * v1) * |ω.1 0 * d| := by
        have := neg_abs_le (2 * (conj (f ω.1) * La 1 f ω.1).re * (ω.1 0 * d))
        rw [abs_mul, abs_mul, abs_two] at this
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg (ω.1 0 * d))
        linarith
      have a2 : 0 ≤ (1 / θ) * (θ * v1 - u * |ω.1 0 * d|) ^ 2 := by positivity
      have a3 : (1 / θ) * (θ * v1 - u * |ω.1 0 * d|) ^ 2 = θ * v1 ^ 2 - 2 * (u * v1) * |ω.1 0 * d| + 1 / θ * (u ^ 2 * |ω.1 0 * d| ^ 2) := by
        field_simp; ring
      rw [sq_abs] at a3
      have a4 : 1 / θ * (u ^ 2 * (ω.1 0 * d) ^ 2) = 1 / θ * (ω.1 0 ^ 2 * d ^ 2 * u ^ 2) := by ring
      linarith
    have k2 : -(2 * (conj (f ω.1) * La 2 f ω.1).re * (ω.1 1 * d)) ≤ θ * v2 ^ 2 + 1 / θ * (ω.1 1 ^ 2 * d ^ 2 * u ^ 2) := by
      have a1 : -(2 * (conj (f ω.1) * La 2 f ω.1).re * (ω.1 1 * d)) ≤ 2 * (u * v2) * |ω.1 1 * d| := by
        have := neg_abs_le (2 * (conj (f ω.1) * La 2 f ω.1).re * (ω.1 1 * d))
        rw [abs_mul, abs_mul, abs_two] at this
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg (ω.1 1 * d))
        linarith
      have a2 : 0 ≤ (1 / θ) * (θ * v2 - u * |ω.1 1 * d|) ^ 2 := by positivity
      have a3 : (1 / θ) * (θ * v2 - u * |ω.1 1 * d|) ^ 2 = θ * v2 ^ 2 - 2 * (u * v2) * |ω.1 1 * d| + 1 / θ * (u ^ 2 * |ω.1 1 * d| ^ 2) := by
        field_simp; ring
      rw [sq_abs] at a3
      have a4 : 1 / θ * (u ^ 2 * (ω.1 1 * d) ^ 2) = 1 / θ * (ω.1 1 ^ 2 * d ^ 2 * u ^ 2) := by ring
      linarith
    have k0 : 0 ≤ θ * ‖La 0 f ω.1‖ ^ 2 := by positivity
    have es : 1 / θ * ((1 - ω.1 2 ^ 2) * d ^ 2 * u ^ 2) = 1 / θ * (ω.1 0 ^ 2 * d ^ 2 * u ^ 2) + 1 / θ * (ω.1 1 ^ 2 * d ^ 2 * u ^ 2) := by
      rw [show 1 - ω.1 2 ^ 2 = ω.1 0 ^ 2 + ω.1 1 ^ 2 by linarith]; ring
    rw [Fin.sum_univ_three, es]
    simp only [hB]
    linarith
  have i3 := integral_mono iB.neg ((iad.const_mul θ).add (iw.const_mul (1 / θ))) yo
  simp only [Pi.neg_apply, Pi.add_apply] at i3
  rw [integral_neg, integral_add (iad.const_mul θ) (iw.const_mul (1 / θ)), integral_const_mul, integral_const_mul] at i3
  change ∫ ω, A ω ∂sg ≤ θ * ad f + 1 / θ * nw _ f
  have : ∫ ω, A ω ∂sg = -∫ ω, Bf ω ∂sg := by linarith
  rw [this]; exact i3

end HR

#print axioms HR.sph_poly
