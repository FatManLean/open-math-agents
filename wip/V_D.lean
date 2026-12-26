import V_C
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### multiplication by the coordinates -/

lemma xc_c1 (i : Fin 3) : ContDiff ℝ 1 (xc i) := vn_cont (xc_mem i)

lemma mom2 (i j : Fin 3) : ip (xc i) (xc j) = if i = j then (4 * Real.pi / 3 : ℂ) else 0 := by
  have h : ∀ a b c : ℕ, (∀ x : E3, conj (xc i x) * xc j x = ((rmon a b c x : ℝ) : ℂ)) → ip (xc i) (xc j) = ((sI a b c : ℝ) : ℂ) := fun a b c h => by
    unfold ip sI
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun ω => h ω.1)
  have s2 : sI 2 0 0 = 4 * Real.pi / 3 := by
    have := sI_up 0 0 0
    rw [sI_zero] at this; norm_num at this; linarith
  have s2' : sI 0 2 0 = 4 * Real.pi / 3 := by rw [← (sI_swap 2 0 0).1, s2]
  have s2'' : sI 0 0 2 = 4 * Real.pi / 3 := by rw [← (sI_swap 0 2 0).2, s2']
  have s1 : sI 1 1 0 = 0 := by
    have := sI_rot 2 0 0
    norm_num at this; exact this
  have s1' : sI 1 0 1 = 0 := by rw [← (sI_swap 1 1 0).2, s1]
  have s1'' : sI 0 1 1 = 0 := by rw [← (sI_swap 1 0 1).1, s1']
  fin_cases i <;> fin_cases j
  · rw [h 2 0 0 fun x => by simp [xc, rmon]; ring, s2]; simp
  · rw [h 1 1 0 fun x => by simp [xc, rmon], s1]; simp
  · rw [h 1 0 1 fun x => by simp [xc, rmon], s1']; simp
  · rw [h 1 1 0 fun x => by simp [xc, rmon]; ring, s1]; simp
  · rw [h 0 2 0 fun x => by simp [xc, rmon]; ring, s2']; simp
  · rw [h 0 1 1 fun x => by simp [xc, rmon], s1'']; simp
  · rw [h 1 0 1 fun x => by simp [xc, rmon]; ring, s1']; simp
  · rw [h 0 1 1 fun x => by simp [xc, rmon]; ring, s1'']; simp
  · rw [h 0 0 2 fun x => by simp [xc, rmon]; ring, s2'']; simp

lemma mom1 (i : Fin 3) : ip 1 (xc i) = 0 := by
  have h : ∀ a b c : ℕ, (∀ x : E3, xc i x = ((rmon a b c x : ℝ) : ℂ)) → ip 1 (xc i) = ((sI a b c : ℝ) : ℂ) := fun a b c h => by
    unfold ip sI
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.one_apply, map_one, one_mul]; exact h ω.1)
  have s1 : sI 0 1 0 = 0 := by
    have := sI_rot 1 0 0
    norm_num at this; exact this
  have s1' : sI 1 0 0 = 0 := by rw [(sI_swap 1 0 0).1, s1]
  have s1'' : sI 0 0 1 = 0 := by rw [← (sI_swap 0 1 0).2, s1]
  fin_cases i
  · rw [h 1 0 0 fun x => by simp [xc, rmon], s1']; simp
  · rw [h 0 1 0 fun x => by simp [xc, rmon], s1]; simp
  · rw [h 0 0 1 fun x => by simp [xc, rmon], s1'']; simp

lemma mom0 : ip (1 : E3 → ℂ) 1 = (4 * Real.pi : ℂ) := by
  unfold ip
  simp only [Pi.one_apply, map_one, one_mul, integral_const, sg_univ, Complex.real_smul, mul_one]
  push_cast; ring

/-- sum of squares of the coordinates -/
lemma xc_sq {x : E3} (hx : ‖x‖ = 1) : ∑ ν, conj (xc ν x) * xc ν x = 1 := by
  have := sph_sq hx
  rw [Fin.sum_univ_three]
  simp only [xc, Complex.conj_ofReal] at this ⊢
  linear_combination this

lemma ip_xc (ν : Fin 3) (f g : E3 → ℂ) : ip f (xc ν * g) = ip (xc ν * f) g :=
  integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, map_mul, xc, Complex.conj_ofReal]; ring)

lemma ip_xc2 {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) : ∑ ν, ip (xc ν * f) (xc ν * g) = ip f g := by
  have cx := fun ν => (xc_c1 ν).continuous
  unfold ip
  rw [← integral_finsetSum _ fun ν _ => ip_int ((cx ν).mul cf) ((cx ν).mul cg)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have := xc_sq (sphn ω)
  simp only [Pi.mul_apply, map_mul]
  calc _ = (∑ ν, conj (xc ν ω.1) * xc ν ω.1) * (conj (f ω.1) * g ω.1) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ => by ring
    _ = _ := by rw [this, one_mul]

lemma nq_xc {f : E3 → ℂ} (cf : Continuous f) : ∑ ν, nq (xc ν * f) = nq f := by
  have h := ip_xc2 cf cf
  simp only [ip_self] at h
  exact_mod_cast h

/-- the Dirichlet form of the products with the coordinates -/
lemma ad_xc {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) : ∑ ν, ad (xc ν * f) = 2 * nq f + ad f := by
  have cx := fun ν => xc_c1 ν
  have cL : ∀ p, Continuous (La p f) := fun p => La_cont p cf
  have cL2 : ∀ ν p, Continuous (La p (xc ν * f)) := fun ν p => La_cont p ((cx ν).mul cf)
  unfold ad nq
  rw [← integral_finsetSum _ fun ν _ => sg_int' (continuous_finsetSum _ fun p _ => (cL2 ν p).norm.pow 2), ← integral_const_mul,
    ← integral_add ((sg_int' (cf.continuous.norm.pow 2)).const_mul 2) (sg_int' (continuous_finsetSum _ fun p _ => (cL p).norm.pow 2))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  obtain ⟨a0, a1, a2, b0, b1, b2, d0, d1, d2⟩ := La_xc ω.1
  have s := sph_sq (sphn ω)
  have s' : ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := by simp only [xc] at s; exact_mod_cast s
  simp only [Fin.sum_univ_three, La_mul _ (cx _) cf, Pi.add_apply, Pi.mul_apply, a0, a1, a2, b0, b1, b2, d0, d1, d2]
  simp only [xc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  set F := f ω.1; set A := La 0 f ω.1; set D := La 1 f ω.1; set K := La 2 f ω.1
  linear_combination (2 * (F.re * F.re + F.im * F.im) + A.re * A.re + A.im * A.im + D.re * D.re + D.im * D.im + K.re * K.re + K.im * K.im) * s'

/-- Dirichlet form of a polynomial through its coefficients -/
lemma ad_coef {L : ℕ} {F : E3 → ℂ} (hF : F ∈ Vn L) : ad F = ∑ j, Lx L j * ‖ip (Yx L j) F‖ ^ 2 ∧ nq F = ∑ j, ‖ip (Yx L j) F‖ ^ 2 := by
  have H := harm L
  have cY := fun j => (vn_cont (H.mem j)).continuous
  have cF := (vn_cont hF).continuous
  have ml := lowP_mem L F
  obtain ⟨h, ch, _, eF, nF, aF, o, _⟩ := low_split2 L (vn_cont hF)
  -- the remainder vanishes on the sphere
  have z : nq h = 0 := by
    have m : F - lowP L F ∈ Vn L := Submodule.sub_mem _ hF ml
    have e : ip h h = ip (F - lowP L F) h := integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Pi.sub_apply]; rw [eF _ (sph_norm ω)]; ring_nf)
    rw [o _ m, ip_self] at e
    exact_mod_cast e
  have mk : F - lowP L F ∈ Vn L := Submodule.sub_mem _ hF ml
  have nk : nq (F - lowP L F) = 0 := by
    rw [← z]; exact nq_congr fun x hx => by simp only [Pi.sub_apply]; rw [eF x hx]; ring
  have ak : ad (F - lowP L F) = 0 := by
    have e := ad_eq mk
    have c := cs_sph (vn_cont mk).continuous (vn_cont (Lam_mem mk)).continuous
    rw [e, nk, zero_mul] at c
    have : ‖((ad (F - lowP L F) : ℝ) : ℂ)‖ = 0 := by
      have := norm_nonneg ((ad (F - lowP L F) : ℝ) : ℂ)
      nlinarith
    rw [norm_eq_zero] at this; exact_mod_cast this
  have oz : ip (F - lowP L F) (Lam (lowP L F)) = 0 := by
    have c := cs_sph (vn_cont mk).continuous (vn_cont (Lam_mem ml)).continuous
    rw [nk, zero_mul] at c
    have := norm_nonneg (ip (F - lowP L F) (Lam (lowP L F)))
    exact norm_eq_zero.1 (by nlinarith)
  have sp := ad_split ml mk oz
  rw [show lowP L F + (F - lowP L F) = F by abel, ak, add_zero] at sp
  have al : ad (lowP L F) = ∑ j, Lx L j * ‖ip (Yx L j) F‖ ^ 2 := by
    obtain ⟨h', ch', _, e', n', a', o', g'⟩ := low_split2 L (vn_cont ml)
    have : ∀ j, ip (Yx L j) (lowP L F) = ip (Yx L j) F := fun j => ip_low_j cF j
    simp only [this] at a'
    have z' : ∀ x, ‖x‖ = 1 → h' x = 0 := fun x hx => by
      have a := e' x hx
      have b : lowP L (lowP L F) = lowP L F := by
        have : lowP L (lowP L F) = ∑ j, ip (Yx L j) (lowP L F) • Yx L j := rfl
        rw [this]; simp only [ip_low_j cF]; rfl
      rw [b] at a; exact (add_eq_left.1 a.symm)
    have := ad_eq ml
    have e2 : ip (lowP L F) (Lam (lowP L F)) = ((∑ j, Lx L j * ‖ip (Yx L j) F‖ ^ 2 : ℝ) : ℂ) := by
      have e : ip (lowP L F) (Lam (lowP L F)) = ip (lowP L F) (∑ j, (ip (Yx L j) F * (Lx L j : ℂ)) • Yx L j) := ip_congr_r fun x hx => by
        have h1 : Lam (lowP L F) x = ∑ j, ip (Yx L j) F * Lam (Yx L j) x := by
          have : lowP L F = ∑ j, ip (Yx L j) F • Yx L j := rfl
          rw [this, Lam_sum _ fun j => Submodule.smul_mem _ _ (H.mem j)]
          exact Finset.sum_congr rfl fun j _ => by rw [Lam_smul _ (H.mem j)]; rfl
        rw [h1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [H.ev j x hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e, ip_sum_r _ (vn_cont ml).continuous fun j => continuous_const.smul (cY j), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_smul_r, ← ip_conj, ip_low_j cF j]
      have : ip (Yx L j) F * conj (ip (Yx L j) F) = ((‖ip (Yx L j) F‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at this ⊢
      linear_combination (Lx L j : ℂ) * this
    rw [e2] at this
    exact_mod_cast this.symm
  exact ⟨sp.trans al, by rw [nF, z, add_zero]⟩

/-- multiplication by the coordinates lowers the degree of a harmonic of degree two only with weight `2/5` -/
lemma low_xc2 {H : E3 → ℂ} (mH : H ∈ Vn 2) (aH : ad H = 6 * nq H) : ∑ ν, ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 ≤ 2 / 5 * nq H := by
  have cH := vn_cont mH
  have mF : ∀ ν, xc ν * H ∈ Vn 3 := fun ν => vn_mul (xc_mem ν) mH
  have key : ∀ ν, ad (xc ν * H) ≤ 12 * nq (xc ν * H) - 10 * ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 := by
    intro ν
    have cF := vn_cont (mF ν)
    obtain ⟨h, ch, sh, eF, nF, aF, o, _⟩ := low_split2 1 cF
    have mk : xc ν * H - lowP 1 (xc ν * H) ∈ Vn 3 := Submodule.sub_mem _ (mF ν) (vn_mono (by norm_num) (lowP_mem 1 _))
    -- the remainder has degree at most three
    have ah : ad h ≤ 12 * nq h := by
      obtain ⟨h', ch', _, e', n', a', o', g'⟩ := low_split2 3 ch
      have z : nq h' = 0 := by
        have m2 : xc ν * H - lowP 1 (xc ν * H) - lowP 3 h ∈ Vn 3 := Submodule.sub_mem _ mk (lowP_mem 3 h)
        have e : ip h' h' = ip (xc ν * H - lowP 1 (xc ν * H) - lowP 3 h) h' := integral_congr_ae (Eventually.of_forall fun ω => by
          simp only [Pi.sub_apply]; rw [eF _ (sph_norm ω), e' _ (sph_norm ω)]; ring_nf)
        rw [o' _ m2, ip_self] at e
        exact_mod_cast e
      have az : ad h' = 0 := by
        -- `h'` agrees near the sphere with a function that vanishes there; use the coefficients instead
        have b : ad (xc ν * H) = ∑ j, Lx 3 j * ‖ip (Yx 3 j) (xc ν * H)‖ ^ 2 := (ad_coef (mF ν)).1
        have b2 : ad (lowP 1 (xc ν * H)) = ∑ j, Lx 1 j * ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 := by
          have := (ad_coef (lowP_mem 1 (xc ν * H))).1
          simpa only [ip_low_j cF.continuous] using this
        have b3 := (ad_coef mk).1
        have oo : ip (xc ν * H - lowP 1 (xc ν * H)) (Lam (lowP 1 (xc ν * H))) = 0 := by
          have : ip (xc ν * H - lowP 1 (xc ν * H)) (Lam (lowP 1 (xc ν * H))) = ip h (Lam (lowP 1 (xc ν * H))) := integral_congr_ae (Eventually.of_forall fun ω => by
            simp only [Pi.sub_apply]; rw [eF _ (sph_norm ω)]; ring_nf)
          rw [this, ← ip_conj, o _ (Lam_mem (lowP_mem 1 _)), map_zero]
        have b4 := ad_split (vn_mono (by norm_num : 1 ≤ 3) (lowP_mem 1 (xc ν * H))) mk oo
        rw [show lowP 1 (xc ν * H) + (xc ν * H - lowP 1 (xc ν * H)) = xc ν * H by abel] at b4
        have b5 : ∀ j, ip (Yx 3 j) (xc ν * H - lowP 1 (xc ν * H)) = ip (Yx 3 j) h := fun j => ip_congr_r fun x hx => by
          simp only [Pi.sub_apply]; rw [eF x hx]; ring
        simp only [b5] at b3
        rw [b2, b3] at b4
        linarith
      rw [a', n', az, z, add_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : j.1.1 ≤ 3 := by have := j.1.2; omega
      have : (j.1.1 : ℝ) ≤ 3 := by exact_mod_cast this
      unfold Lx; nlinarith [Nat.cast_nonneg (α := ℝ) j.1.1]
    have la : ∑ j, Lx 1 j * ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 ≤ 2 * ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : j.1.1 ≤ 1 := by have := j.1.2; omega
      have : (j.1.1 : ℝ) ≤ 1 := by exact_mod_cast this
      unfold Lx; nlinarith [Nat.cast_nonneg (α := ℝ) j.1.1]
    rw [aF]; linarith
  have s := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 3))) => key ν
  rw [ad_xc cH, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, nq_xc cH.continuous, aH] at s
  linarith

end HR

#print axioms HR.low_xc2
