import Z_G
import Z_O
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-- a polynomial in the third coordinate -/
noncomputable def zp (q : Polynomial ℝ) (x : E3) : ℂ := ((q.eval (x 2) : ℝ) : ℂ)

/-- the coordinate `x₀ + i x₁` -/
noncomputable def ww (x : E3) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- coordinates as functions -/
noncomputable def xc (i : Fin 3) (x : E3) : ℂ := (x i : ℂ)

lemma xc_mem (i : Fin 3) : xc i ∈ Vn 1 := by
  fin_cases i
  · have : xc 0 = mon 1 0 0 := by funext x; simp [xc, mon]
    exact this ▸ mon_mem (by omega)
  · have : xc 1 = mon 0 1 0 := by funext x; simp [xc, mon]
    exact this ▸ mon_mem (by omega)
  · have : xc 2 = mon 0 0 1 := by funext x; simp [xc, mon]
    exact this ▸ mon_mem (by omega)

lemma ww_eq : ww = xc 0 + Complex.I • xc 1 := by funext x; simp [ww, xc]

lemma ww_mem : ww ∈ Vn 1 := ww_eq ▸ Submodule.add_mem _ (xc_mem 0) (Submodule.smul_mem _ _ (xc_mem 1))

lemma one_mem (n : ℕ) : (1 : E3 → ℂ) ∈ Vn n := by
  have : (1 : E3 → ℂ) = mon 0 0 0 := by funext x; simp [mon]
  exact this ▸ mon_mem (by omega)

lemma pow_mem {f : E3 → ℂ} (h : f ∈ Vn 1) (n : ℕ) : f ^ n ∈ Vn n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem 0
  | succ n ih => rw [pow_succ]; exact vn_mul ih h

lemma zp_mem (q : Polynomial ℝ) : zp q ∈ Vn q.natDegree := by
  have : zp q = ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) • mon 0 0 k := by
    funext x
    rw [Finset.sum_apply, zp, Polynomial.eval_eq_sum_range]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [mon]
  rw [this]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (mon_mem (by have := Finset.mem_range.1 hk; omega))

lemma zp_add (p q : Polynomial ℝ) : zp (p + q) = zp p + zp q := by funext x; simp [zp]
lemma zp_mul (p q : Polynomial ℝ) : zp (p * q) = zp p * zp q := by funext x; simp [zp]
lemma zp_X : zp Polynomial.X = xc 2 := by funext x; simp [zp, xc]

lemma xc_pd (i α : Fin 3) (x : E3) : pd (xc i) α x = if α = i then 1 else 0 := by
  have h : fderiv ℝ (xc i) x = _ := (co_deriv i x).fderiv
  unfold pd
  rw [h]
  fin_cases i <;> fin_cases α <;> simp [e]

lemma zp_pd (q : Polynomial ℝ) (α : Fin 3) (x : E3) : pd (zp q) α x = if α = 2 then zp (derivative q) x else 0 := by
  have h1 : HasFDerivAt (fun x : E3 => q.eval (x 2)) ((derivative q).eval (x 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x :=
    (q.hasDerivAt (x 2)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (zp q) (Complex.ofRealCLM.comp ((derivative q).eval (x 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) x :=
    (Complex.ofRealCLM.hasFDerivAt).comp x h1
  unfold pd
  rw [h2.fderiv]
  fin_cases α <;> simp [e, zp]

lemma La_xc (x : E3) : La 0 (xc 0) x = -xc 1 x ∧ La 0 (xc 1) x = xc 0 x ∧ La 0 (xc 2) x = 0 ∧
    La 1 (xc 0) x = -xc 2 x ∧ La 1 (xc 1) x = 0 ∧ La 1 (xc 2) x = xc 0 x ∧
    La 2 (xc 0) x = 0 ∧ La 2 (xc 1) x = -xc 2 x ∧ La 2 (xc 2) x = xc 1 x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [La, Lo, xc_pd] <;> simp [xc]

lemma La_zp (q : Polynomial ℝ) (x : E3) : La 0 (zp q) x = 0 ∧ La 1 (zp q) x = xc 0 x * zp (derivative q) x ∧
    La 2 (zp q) x = xc 1 x * zp (derivative q) x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [La, Lo, zp_pd] <;> simp [xc]

lemma La_ww (x : E3) : La 0 ww x = Complex.I * ww x ∧ La 1 ww x = -xc 2 x ∧ La 2 ww x = -Complex.I * xc 2 x := by
  have c := fun i => vn_cont (xc_mem i)
  have ci : ContDiff ℝ 1 (Complex.I • xc 1) := contDiff_const.smul (c 1)
  obtain ⟨a0, a1, _, b0, b1, _, d0, d1, _⟩ := La_xc x
  have k : ∀ p, La p ww x = La p (xc 0) x + Complex.I * La p (xc 1) x := fun p => by
    rw [ww_eq, La_add p (c 0) ci, La_smul p _ (c 1)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [k, a0, a1, ww, xc, xc]; linear_combination (-(x 1 : ℂ)) * Complex.I_sq
  · rw [k, b0, b1]; ring
  · rw [k, d0, d1]; ring

lemma La_wpow (m : ℕ) (x : E3) : La 0 (ww ^ m) x = Complex.I * m * ww x ^ m ∧ La 1 (ww ^ m) x = -(m * xc 2 x * ww x ^ (m - 1)) ∧
    La 2 (ww ^ m) x = -(Complex.I * m * xc 2 x * ww x ^ (m - 1)) := by
  induction m with
  | zero =>
    have : ∀ p, La p (1 : E3 → ℂ) x = 0 := fun p => by
      have h : ∀ α, pd (1 : E3 → ℂ) α x = 0 := fun α => by
        unfold pd; rw [show (1 : E3 → ℂ) = fun _ => 1 from rfl]; simp
      simp [La, Lo, h]
    simp [this]
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    obtain ⟨w0, w1, w2⟩ := La_ww x
    have cm := vn_cont (pow_mem ww_mem m)
    have cw := vn_cont ww_mem
    have k : ∀ p, La p (ww ^ (m + 1)) x = La p (ww ^ m) x * ww x + ww x ^ m * La p ww x := fun p => by
      rw [pow_succ, La_mul p cm cw]; rfl
    have pw : (m : ℂ) * ww x ^ (m - 1) * ww x = m * ww x ^ m := by
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [k, h0, w0]; push_cast; ring
    · rw [k, h1, w1, Nat.add_sub_cancel]; push_cast; linear_combination (-xc 2 x) * pw
    · rw [k, h2, w2, Nat.add_sub_cancel]; push_cast; linear_combination (-Complex.I * xc 2 x) * pw

/-- the functions `(x₀+ix₁)^m q(x₂)` -/
noncomputable def yf (m : ℕ) (q : Polynomial ℝ) : E3 → ℂ := ww ^ m * zp q

lemma yf_mem (m : ℕ) (q : Polynomial ℝ) : yf m q ∈ Vn (m + q.natDegree) := vn_mul (pow_mem ww_mem m) (zp_mem q)

lemma sph_sq {x : E3} (hx : ‖x‖ = 1) : xc 0 x ^ 2 + xc 1 x ^ 2 + xc 2 x ^ 2 = 1 := by
  have : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
  simp only [Real.norm_eq_abs, sq_abs] at this
  simp only [xc]; exact_mod_cast this

/-- the angular Laplacian of `(x₀+ix₁)^m q(x₂)` on the sphere -/
theorem Lam_yf (m : ℕ) (q : Polynomial ℝ) {x : E3} (hx : ‖x‖ = 1) :
    Lam (yf m q) x = -(ww x ^ m * zp ((1 - Polynomial.X ^ 2) * derivative (derivative q) - (2 * (m + 1) : ℕ) * (Polynomial.X * derivative q) -
      (m * (m + 1) : ℕ) * q) x) := by
  have cw : ∀ m, ContDiff ℝ 1 (ww ^ m) := fun m => vn_cont (pow_mem ww_mem m)
  have cz : ∀ q, ContDiff ℝ 1 (zp q) := fun q => vn_cont (zp_mem q)
  have cx : ∀ i, ContDiff ℝ 1 (xc i) := fun i => vn_cont (xc_mem i)
  have mul3 : ∀ {f g : E3 → ℂ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ContDiff ℝ 1 (f * g) := fun hf hg => hf.mul hg
  -- first derivatives as functions
  have F0 : La 0 (yf m q) = (Complex.I * m) • (ww ^ m * zp q) := by
    funext x; rw [yf, La_mul 0 (cw m) (cz q)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, (La_wpow m x).1, (La_zp q x).1]; ring
  have F1 : La 1 (yf m q) = xc 0 * (ww ^ m * zp (derivative q)) + (-(m : ℂ)) • (xc 2 * (ww ^ (m - 1) * zp q)) := by
    funext x; rw [yf, La_mul 1 (cw m) (cz q)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, (La_wpow m x).2.1, (La_zp q x).2.1]; ring
  have F2 : La 2 (yf m q) = xc 1 * (ww ^ m * zp (derivative q)) + (-(Complex.I * m)) • (xc 2 * (ww ^ (m - 1) * zp q)) := by
    funext x; rw [yf, La_mul 2 (cw m) (cz q)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, (La_wpow m x).2.2, (La_zp q x).2.2]; ring
  -- second derivatives
  have G0 : La 0 (La 0 (yf m q)) x = -(m : ℂ) ^ 2 * (ww x ^ m * zp q x) := by
    rw [F0, La_smul 0 _ (mul3 (cw m) (cz q)), La_mul 0 (cw m) (cz q)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, (La_wpow m x).1, (La_zp q x).1]
    linear_combination ((m : ℂ) ^ 2 * ww x ^ m * zp q x) * Complex.I_sq
  have ex : ∀ p (i : Fin 3) (k : ℕ) (r : Polynomial ℝ), La p (xc i * (ww ^ k * zp r)) x =
      La p (xc i) x * (ww x ^ k * zp r x) + xc i x * (La p (ww ^ k) x * zp r x + ww x ^ k * La p (zp r) x) := fun p i k r => by
    rw [La_mul p (cx i) (mul3 (cw k) (cz r)), La_mul p (cw k) (cz r)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  have cy : ∀ (i : Fin 3) (k : ℕ) (r : Polynomial ℝ), ContDiff ℝ 1 (xc i * (ww ^ k * zp r)) := fun i k r => mul3 (cx i) (mul3 (cw k) (cz r))
  have cs : ∀ (c : ℂ) (i : Fin 3) (k : ℕ) (r : Polynomial ℝ), ContDiff ℝ 1 (c • (xc i * (ww ^ k * zp r))) := fun c i k r => contDiff_const.smul (cy i k r)
  obtain ⟨_, _, _, b0, _, b2, _, d1, d2⟩ := La_xc x
  have G1 : La 1 (La 1 (yf m q)) x = -xc 2 x * (ww x ^ m * zp (derivative q) x) +
      xc 0 x * (-(m * xc 2 x * ww x ^ (m - 1)) * zp (derivative q) x + ww x ^ m * (xc 0 x * zp (derivative (derivative q)) x)) +
      (-(m : ℂ)) * (xc 0 x * (ww x ^ (m - 1) * zp q x) + xc 2 x * (-((m - 1 : ℕ) * xc 2 x * ww x ^ (m - 1 - 1)) * zp q x + ww x ^ (m - 1) * (xc 0 x * zp (derivative q) x))) := by
    rw [F1, La_add 1 (cy _ _ _) (cs _ _ _ _), La_smul 1 _ (cy _ _ _)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex, b0, b2, (La_wpow _ x).2.1, (La_zp _ x).2.1]
  have G2 : La 2 (La 2 (yf m q)) x = -xc 2 x * (ww x ^ m * zp (derivative q) x) +
      xc 1 x * (-(Complex.I * m * xc 2 x * ww x ^ (m - 1)) * zp (derivative q) x + ww x ^ m * (xc 1 x * zp (derivative (derivative q)) x)) +
      (-(Complex.I * m)) * (xc 1 x * (ww x ^ (m - 1) * zp q x) + xc 2 x * (-(Complex.I * (m - 1 : ℕ) * xc 2 x * ww x ^ (m - 1 - 1)) * zp q x + ww x ^ (m - 1) * (xc 1 x * zp (derivative q) x))) := by
    rw [F2, La_add 2 (cy _ _ _) (cs _ _ _ _), La_smul 2 _ (cy _ _ _)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex, d1, d2, (La_wpow _ x).2.2, (La_zp _ x).2.2]
  have pw : (m : ℂ) * ww x ^ (m - 1) * (xc 0 x + Complex.I * xc 1 x) = m * ww x ^ m := by
    have : xc 0 x + Complex.I * xc 1 x = ww x := rfl
    rw [this]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have s := sph_sq hx
  have ez : zp ((1 - Polynomial.X ^ 2) * derivative (derivative q) - (2 * (m + 1) : ℕ) * (Polynomial.X * derivative q) - (m * (m + 1) : ℕ) * q) x =
      (1 - xc 2 x ^ 2) * zp (derivative (derivative q)) x - 2 * (m + 1) * (xc 2 x * zp (derivative q) x) - m * (m + 1) * zp q x := by
    simp only [zp, xc, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast; ring
  unfold Lam
  rw [Fin.sum_univ_three, G0, G1, G2, ez]
  have i2 := Complex.I_sq
  linear_combination (-(ww x ^ m * zp (derivative (derivative q)) x)) * s + (2 * xc 2 x * zp (derivative q) x + zp q x) * pw +
    (-(m : ℂ) * ((m - 1 : ℕ) : ℂ) * xc 2 x ^ 2 * ww x ^ (m - 1 - 1) * zp q x) * i2

end HR

#print axioms HR.Lam_yf
