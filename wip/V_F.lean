import V_E
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-- coefficients of a triple of functions -/
noncomputable def cA (φ : Fin 3 → E3 → ℂ) (j : Jx 1) : ℂ := ∑ ν, conj (al j ν) * ip 1 (φ ν)
noncomputable def cB (φ : Fin 3 → E3 → ℂ) (j : Jx 1) : ℂ := ∑ ν, ip (VB j ν) (φ ν)

lemma nb_pos (j : Jx 1) : 0 < nb j := by unfold nb; split_ifs <;> norm_num

/-- Bessel's inequality for triples -/
lemma bessel_v {K : Type} [Fintype K] [DecidableEq K] {v : K → Fin 3 → E3 → ℂ} (cv : ∀ k ν, Continuous (v k ν)) {n : K → ℝ} (hn : ∀ k, 0 < n k)
    (g : ∀ i j, ∑ ν, ip (v i ν) (v j ν) = if i = j then ((n j : ℝ) : ℂ) else 0) {φ : Fin 3 → E3 → ℂ} (cφ : ∀ ν, Continuous (φ ν)) :
    ∑ k, ‖∑ ν, ip (v k ν) (φ ν)‖ ^ 2 / n k ≤ ∑ ν, nq (φ ν) := by
  set c : K → ℂ := fun k => ∑ ν, ip (v k ν) (φ ν) with hc
  set a : K → ℂ := fun k => c k / n k with ha
  have cs : ∀ ν, Continuous (∑ k, a k • v k ν) := fun ν => by
    have : (∑ k, a k • v k ν) = fun x => ∑ k, a k * v k ν x := by funext x; rw [Finset.sum_apply]; rfl
    rw [this]; exact continuous_finsetSum _ fun k _ => continuous_const.mul (cv k ν)
  have e1 : ∑ ν, ip (∑ k, a k • v k ν) (φ ν) = ((∑ k, ‖c k‖ ^ 2 / n k : ℝ) : ℂ) := by
    have : ∀ ν, ip (∑ k, a k • v k ν) (φ ν) = ∑ k, conj (a k) * ip (v k ν) (φ ν) := fun ν => by
      rw [ip_sum_l _ (cφ ν) fun k => continuous_const.smul (cv k ν)]
      exact Finset.sum_congr rfl fun k _ => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
    simp only [this]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    change conj (c k / n k) * c k = _
    have : conj (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, this]; push_cast; ring
  have e2 : ∑ ν, ip (∑ k, a k • v k ν) (∑ k, a k • v k ν) = ((∑ k, ‖c k‖ ^ 2 / n k : ℝ) : ℂ) := by
    have : ∀ ν, ip (∑ k, a k • v k ν) (∑ k, a k • v k ν) = ∑ k, ∑ l, conj (a k) * (a l * ip (v k ν) (v l ν)) := fun ν => by
      rw [ip_sum_l _ (cs ν) fun k => continuous_const.smul (cv k ν)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ip_conj, ip_smul_r, map_mul, ip_conj, ip_sum_r _ (cv k ν) fun l => continuous_const.smul (cv l ν), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [ip_smul_r]
    simp only [this]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, g, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hk : (n k : ℂ) ≠ 0 := by exact_mod_cast (hn k).ne'
    have : conj (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [ha]
    rw [map_div₀, Complex.conj_ofReal]
    push_cast at this ⊢
    field_simp
    linear_combination this
  have pos : 0 ≤ ∑ ν, nq (φ ν - ∑ k, a k • v k ν) := Finset.sum_nonneg fun ν _ => nq_nn _
  have e3 : ∀ ν, ((nq (φ ν - ∑ k, a k • v k ν) : ℝ) : ℂ) = ((nq (φ ν) : ℝ) : ℂ) - conj (ip (∑ k, a k • v k ν) (φ ν)) - ip (∑ k, a k • v k ν) (φ ν) +
      ip (∑ k, a k • v k ν) (∑ k, a k • v k ν) := fun ν => by
    have cd : Continuous (φ ν - ∑ k, a k • v k ν) := (cφ ν).sub (cs ν)
    rw [← ip_self, ip_sub_r cd (cφ ν) (cs ν), ← ip_conj _ (φ ν - _), ip_sub_r (cφ ν) (cφ ν) (cs ν), ← ip_conj _ (φ ν - _), ip_sub_r (cs ν) (cφ ν) (cs ν), map_sub, map_sub,
      ip_self, ip_conj, ip_conj, Complex.conj_ofReal, ip_conj]
    ring
  have e4 : ((∑ ν, nq (φ ν - ∑ k, a k • v k ν) : ℝ) : ℂ) = ((∑ ν, nq (φ ν) - ∑ k, ‖c k‖ ^ 2 / n k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← map_sum, e1, e2, Complex.conj_ofReal]; push_cast; ring
  have e5 : ∑ ν, nq (φ ν - ∑ k, a k • v k ν) = ∑ ν, nq (φ ν) - ∑ k, ‖c k‖ ^ 2 / n k := Complex.ofReal_injective e4
  rw [e5] at pos; linarith

/-- the channels of the exchange fields -/
theorem bessel_p {φ : Fin 3 → E3 → ℂ} (cφ : ∀ ν, Continuous (φ ν)) :
    ∑ j, (3 * ‖cA φ j‖ ^ 2 + ‖cB φ j‖ ^ 2 / nb j) ≤ ∑ ν, nq (φ ν) := by
  have co := one_c1.continuous
  let K := {j : Jx 1 // j.1.1 ≠ 0} ⊕ Jx 1
  let v : K → Fin 3 → E3 → ℂ := Sum.elim (fun j ν => al j.1 ν • 1) VB
  let n : K → ℝ := Sum.elim (fun _ => 1 / 3) nb
  have cv : ∀ k ν, Continuous (v k ν) := by
    rintro (k | k) ν
    · exact continuous_const.smul co
    · exact (vn_cont (VB_mem k ν)).continuous
  have hn : ∀ k, 0 < n k := by rintro (k | k); · norm_num [n]
                               · exact nb_pos k
  have ca : ∀ (c : ℂ) (f : E3 → ℂ), ip (c • 1) f = conj c * ip 1 f := fun c f => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
  have g : ∀ i j, ∑ ν, ip (v i ν) (v j ν) = if i = j then ((n j : ℝ) : ℂ) else 0 := by
    rintro (i | i) (j | j)
    · have h := al_gram i.1 j.1
      simp only [v, Sum.elim_inl, ca, ip_smul_r, mom0]
      have e : ∑ ν, conj (al i.1 ν) * (al j.1 ν * (4 * (Real.pi : ℂ))) = 4 * Real.pi * ∑ ν, conj (al i.1 ν) * al j.1 ν := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
      rw [e, h]
      have hj : nb j.1 = 2 / 3 := by rw [nb, if_neg j.2]
      by_cases hij : i = j
      · rw [if_pos (congrArg Subtype.val hij), if_pos (congrArg Sum.inl hij), hj]; simp only [n, Sum.elim_inl]; norm_num
      · rw [if_neg fun h => hij (Subtype.ext h), if_neg fun h => hij (Sum.inl.inj h)]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, ca, ip_one_VB, mul_zero, Finset.sum_const_zero]
      rw [if_neg (by simp)]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, ip_smul_r]
      rw [if_neg (by simp)]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [← ip_conj, ip_one_VB, map_zero, mul_zero]
    · simp only [v, Sum.elim_inr, VB_gram, n]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos (congrArg Sum.inr hij)]
      · rw [if_neg hij, if_neg fun h => hij (Sum.inr.inj h)]
  have h := bessel_v cv hn g cφ
  refine le_trans (le_of_eq ?_) h
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  have z : ∀ j : Jx 1, j.1.1 = 0 → cA φ j = 0 := fun j h => by simp [cA, al_zero h]
  have e1 : ∑ j, 3 * ‖cA φ j‖ ^ 2 = ∑ j ∈ univ.filter fun j : Jx 1 => j.1.1 ≠ 0, 3 * ‖cA φ j‖ ^ 2 :=
    (Finset.sum_filter_of_ne fun j _ hj hz => hj (by rw [z j hz]; simp)).symm
  rw [e1, Finset.sum_subtype (p := fun j : Jx 1 => j.1.1 ≠ 0) _ fun x => by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [v, n, Sum.elim_inl, ca, cA]; ring

/-- the part of the energy of the fields that sees only degrees above the first -/
lemma ex_p_high {h : E3 → ℂ} (ch : ContDiff ℝ 1 h) (oh : ∀ k ∈ Vn 1, ip k h = 0) {ψ : Fin 3 → E3 → ℂ} (cψ : ∀ ν, ContDiff ℝ 1 (ψ ν)) (oψ : ∀ ν, ip 1 (ψ ν) = 0)
    {B κ : ℝ} (hB : 0 < B) :
    -(κ ^ 2 / (4 * B) * (1 / 6 * nq h + 2 / 15 * ∑ j, ‖ip (Yx 2 j) h‖ ^ 2)) ≤ B * ∑ ν, ad (ψ ν) - κ * (∑ ν, ip (xc ν * h) (ψ ν)).re := by
  have cx := fun ν => (xc_c1 ν)
  -- the part of degree two
  set H := lowP 2 h with hH
  have mH : H ∈ Vn 2 := lowP_mem 2 h
  have cYH : ∀ j : Jx 2, ip (Yx 2 j) H = ip (Yx 2 j) h := fun j => ip_low_j ch.continuous j
  have nH : nq H = ∑ j, ‖ip (Yx 2 j) h‖ ^ 2 := by rw [(ad_coef mH).2]; simp only [cYH]
  have aH : ad H = 6 * nq H := by
    rw [(ad_coef mH).1, nH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cYH]
    by_cases hj : j.1.1 ≤ 1
    · rw [oh _ (vn_mono hj (Yx_mem 2 j))]; simp
    · have : j.1.1 = 2 := by have := j.1.2; omega
      rw [Lx, this]; norm_num
  have T := low_xc2 mH aH
  -- the first-degree part of `ω h` comes from the part of degree two
  have eT : ∀ ν (j : Jx 1), ip (Yx 1 j) (xc ν * h) = ip (Yx 1 j) (xc ν * H) := fun ν j => by
    have m2 : xc ν * Yx 1 j ∈ Vn 2 := vn_mul (xc_mem ν) ((harm 1).mem j)
    obtain ⟨k, ck, _, e, _, _, o, _⟩ := low_split2 2 ch
    rw [ip_xc, ip_xc]
    have : ip (xc ν * Yx 1 j) h = ip (xc ν * Yx 1 j) (H + k) := ip_congr_r fun x hx => e x hx
    rw [this, ip_add_r (vn_cont m2).continuous (vn_cont mH).continuous ck.continuous, o _ m2, add_zero]
  have key : ∀ ν, -(κ ^ 2 / (4 * B) * (1 / 6 * nq (xc ν * h) + 1 / 3 * ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2)) ≤ B * ad (ψ ν) - κ * (ip (xc ν * h) (ψ ν)).re := by
    intro ν
    have cF : ContDiff ℝ 1 (xc ν * h) := (cx ν).mul ch
    obtain ⟨r, cr, _, eF, nF, _, oF, _⟩ := low_split2 1 cF
    obtain ⟨k, ck, _, eψ, _, aψ, ok, gk⟩ := low_split2 1 (cψ ν)
    rw [ip_split cr.continuous ck.continuous eF eψ oF ok, Complex.add_re, aψ]
    simp only [eT] at nF ⊢
    set t := ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ ^ 2 with ht
    set s := ∑ j, ‖ip (Yx 1 j) (ψ ν)‖ ^ 2 with hs
    have t0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- the constant part of the field vanishes
    have la : ∑ j, Lx 1 j * ‖ip (Yx 1 j) (ψ ν)‖ ^ 2 = 2 * s := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1.1 = 0
      · obtain ⟨c, hc⟩ := Y1_const hj
        have : ip (Yx 1 j) (ψ ν) = 0 := by rw [hc, ← ip_conj, ip_smul_r, ← ip_conj, oψ]; simp
        rw [this]; simp
      · have : j.1.1 = 1 := by have := j.1.2; omega
        rw [Lx, this]; norm_num
    have sq : ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := fun z => sq_le_sq' (by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]) (Complex.re_le_norm z)
    have c1 : (∑ j, conj (ip (Yx 1 j) (xc ν * H)) * ip (Yx 1 j) (ψ ν)).re ^ 2 ≤ t * s := by
      refine (sq _).trans ?_
      have h1 : ‖∑ j, conj (ip (Yx 1 j) (xc ν * H)) * ip (Yx 1 j) (ψ ν)‖ ≤ ∑ j, ‖ip (Yx 1 j) (xc ν * H)‖ * ‖ip (Yx 1 j) (ψ ν)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, RCLike.norm_conj]))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have c2 : (ip r k).re ^ 2 ≤ nq r * nq k := (sq _).trans (cs_sph cr.continuous ck.continuous)
    have y1 := young (κ := κ) (δ := 2 * B) (by positivity) c1 t0 s0
    have y2 := young (κ := κ) (δ := 6 * B) (by positivity) c2 (nq_nn r) (nq_nn k)
    have g := mul_le_mul_of_nonneg_left gk hB.le
    norm_num at g
    have e1 : κ ^ 2 / (4 * (2 * B)) * t = κ ^ 2 / (4 * B) * (1 / 2 * t) := by field_simp; ring
    have e2 : κ ^ 2 / (4 * (6 * B)) * nq r = κ ^ 2 / (4 * B) * (1 / 6 * nq r) := by field_simp; ring
    rw [e1] at y1; rw [e2] at y2
    rw [la]
    have e3 : κ ^ 2 / (4 * B) * (1 / 6 * nq (xc ν * h) + 1 / 3 * t) = κ ^ 2 / (4 * B) * (1 / 2 * t) + κ ^ 2 / (4 * B) * (1 / 6 * nq r) := by rw [nF]; ring
    rw [e3]
    nlinarith
  have s := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 3))) => key ν
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, nq_xc ch.continuous, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum] at s
  refine le_trans ?_ s
  rw [nH] at T
  have p : 0 ≤ κ ^ 2 / (4 * B) := by positivity
  have := mul_le_mul_of_nonneg_left T p
  nlinarith

/-- **exchange with a full `p` shell on the sphere** -/
theorem ex_p {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) {φ : Fin 3 → E3 → ℂ} (cφ : ∀ ν, ContDiff ℝ 1 (φ ν)) {B κ : ℝ} (hB : 0 < B) :
    ∑ j, (B * (lb j / nb j) * ‖cB φ j‖ ^ 2 - κ * (conj (ip (Yx 1 j) f) * (cA φ j + cB φ j)).re) -
      κ ^ 2 / (4 * B) * (1 / 6 * (nq f - ∑ j, ‖ip (Yx 1 j) f‖ ^ 2) + 2 / 15 * ∑ j ∈ univ.filter (fun j : Jx 2 => j.1.1 = 2), ‖ip (Yx 2 j) f‖ ^ 2) ≤
      B * ∑ ν, ad (φ ν) - κ * (∑ ν, ip (xc ν * f) (φ ν)).re := by
  have cY := fun j => (vn_cont ((harm 1).mem j))
  have cx := fun ν => (xc_c1 ν)
  have cV := fun j ν => vn_cont (VB_mem j ν)
  have co := one_c1.continuous
  obtain ⟨h, ch, _, ef, nf, _, oh, _⟩ := low_split2 1 cf
  -- remove the known components of the fields
  set γ : Jx 1 → ℂ := fun j => cB φ j / nb j with hγ
  let g : Fin 3 → E3 → ℂ := fun ν => ((1 / (4 * Real.pi) : ℂ) * ip 1 (φ ν)) • 1 + ∑ j, γ j • VB j ν
  have mg : ∀ ν, g ν ∈ Vn 2 := fun ν => Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem 2)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (VB_mem j ν))
  have cg := fun ν => vn_cont (mg ν)
  have csV : ∀ ν, Continuous (∑ j, γ j • VB j ν) := fun ν => (vn_cont (Submodule.sum_mem (Vn 2) fun j _ => Submodule.smul_mem _ (γ j) (VB_mem j ν))).continuous
  let ψ : Fin 3 → E3 → ℂ := fun ν => φ ν - g ν
  have cψ : ∀ ν, ContDiff ℝ 1 (ψ ν) := fun ν => (cφ ν).sub (cg ν)
  have ig : ∀ {F : E3 → ℂ} (_ : Continuous F) (ν : Fin 3), ip F (g ν) = ((1 / (4 * Real.pi) : ℂ) * ip 1 (φ ν)) * ip F 1 + ∑ j, γ j * ip F (VB j ν) := fun {F} hF ν => by
    change ip F (((1 / (4 * Real.pi) : ℂ) * ip 1 (φ ν)) • 1 + ∑ j, γ j • VB j ν) = _
    rw [ip_add_r hF (continuous_const.smul co) (csV ν), ip_smul_r, ip_sum_r _ hF fun j => continuous_const.smul (cV j ν).continuous]
    simp only [ip_smul_r]
  have oψ : ∀ ν, ip 1 (ψ ν) = 0 := fun ν => by
    change ip 1 (φ ν - g ν) = 0
    rw [ip_sub_r co (cφ ν).continuous (cg ν).continuous, ig co, mom0]
    simp only [ip_one_VB, mul_zero, Finset.sum_const_zero, add_zero]
    have := pi0; field_simp; ring
  have oV : ∀ j, ∑ ν, ip (VB j ν) (ψ ν) = 0 := fun j => by
    have e : ∀ ν, ip (VB j ν) (ψ ν) = ip (VB j ν) (φ ν) - ∑ i, γ i * ip (VB j ν) (VB i ν) := fun ν => by
      change ip (VB j ν) (φ ν - g ν) = _
      rw [ip_sub_r (cV j ν).continuous (cφ ν).continuous (cg ν).continuous, ig (cV j ν).continuous, ← ip_conj 1 (VB j ν), ip_one_VB, map_zero, mul_zero, zero_add]
    simp only [e, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, VB_gram, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : (nb j : ℂ) ≠ 0 := by exact_mod_cast (nb_pos j).ne'
    simp only [hγ]; rw [div_mul_cancel₀ _ this]; exact sub_self _
  -- Dirichlet forms
  have Lg : ∀ ν x, ‖x‖ = 1 → Lam (g ν) x = (∑ j, (γ j * lb j) • VB j ν) x := fun ν x hx => by
    change Lam (((1 / (4 * Real.pi) : ℂ) * ip 1 (φ ν)) • 1 + ∑ j, γ j • VB j ν) x = _
    have L1 : Lam (1 : E3 → ℂ) x = 0 := by
      unfold Lam
      simp only [La_one]
      have : ∀ p, La p (0 : E3 → ℂ) x = 0 := fun p => by
        have := La_smul p 0 (xc_c1 0); rw [zero_smul, zero_smul] at this; rw [this]; rfl
      simp [this]
    rw [Lam_add (Submodule.smul_mem _ _ (one_mem 2)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (VB_mem j ν)), Lam_smul _ (one_mem 2), L1,
      Lam_sum _ fun j => Submodule.smul_mem _ _ (VB_mem j ν), Finset.sum_apply, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by rw [Lam_smul _ (VB_mem j ν), VB_lam j ν hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have csL : ∀ ν, Continuous (∑ j, (γ j * lb j) • VB j ν) := fun ν => (vn_cont (Submodule.sum_mem (Vn 2) fun j _ => Submodule.smul_mem _ (γ j * lb j) (VB_mem j ν))).continuous
  have adφ : ∑ ν, ad (φ ν) = ∑ j, lb j / nb j * ‖cB φ j‖ ^ 2 + ∑ ν, ad (ψ ν) := by
    have a1 : ∀ ν, ((ad (φ ν) : ℝ) : ℂ) = ip (g ν) (Lam (g ν)) + (ad (ψ ν) : ℂ) + (ip (Lam (g ν)) (ψ ν) + conj (ip (Lam (g ν)) (ψ ν))) := fun ν => by
      obtain ⟨ψ', cψ', sψ', eψ', _⟩ : ∃ ψ' : E3 → ℂ, ContDiff ℝ 1 ψ' ∧ HasCompactSupport ψ' ∧ (∀ x, ‖x‖ = 1 → ψ' =ᶠ[𝓝 x] ψ ν) ∧ True := by
        refine ⟨(fun x => (cu 1 x : ℂ)) * ψ ν, (Complex.ofRealCLM.contDiff.comp (cu_c1 1)).mul (cψ ν),
          HasCompactSupport.mul_right ((cu_supp 1).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero), fun x hx => ?_, trivial⟩
        filter_upwards [cu1_near hx] with z hz
        simp only [Pi.mul_apply]; rw [hz, one_mul]
      have b := byparts1 (mg ν) cψ' sψ'
      have b1 : ∀ p, ip (La p (g ν)) (La p ψ') = ip (La p (g ν)) (La p (ψ ν)) := fun p => ip_congr_r fun x hx => by simp only [La, Lo, pd, (eψ' x hx).fderiv_eq]
      have b2 : ip (Lam (g ν)) ψ' = ip (Lam (g ν)) (ψ ν) := ip_congr_r fun x hx => (eψ' x hx).self_of_nhds
      simp only [b1, b2] at b
      have s : φ ν = g ν + ψ ν := by change φ ν = g ν + (φ ν - g ν); abel
      have cL1 : ∀ p, Continuous (La p (g ν)) := fun p => La_cont p (cg ν)
      have cL2 : ∀ p, Continuous (La p (ψ ν)) := fun p => La_cont p (cψ ν)
      have e1 : ∀ p, nq (La p (φ ν)) = nq (La p (g ν)) + nq (La p (ψ ν)) + 2 * (ip (La p (g ν)) (La p (ψ ν))).re := fun p => by
        rw [s, La_add p (cg ν) (cψ ν), nq_add (cL1 p) (cL2 p)]
      rw [ad_sum (cφ ν), ad_eq (mg ν), ad_sum (cg ν), ad_sum (cψ ν), ← b]
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have r := Complex.add_conj (∑ p, ip (La p (g ν)) (La p (ψ ν)))
      rw [Complex.re_sum] at r
      rw [r]; push_cast; ring
    have a2 : ∑ ν, ip (Lam (g ν)) (ψ ν) = 0 := by
      have : ∀ ν, ip (Lam (g ν)) (ψ ν) = ∑ j, conj (γ j * lb j) * ip (VB j ν) (ψ ν) := fun ν => by
        have c : ip (Lam (g ν)) (ψ ν) = ip (∑ j, (γ j * lb j) • VB j ν) (ψ ν) := integral_congr_ae (Eventually.of_forall fun ω => by simp only; rw [Lg ν _ (sph_norm ω)])
        rw [c, ip_sum_l _ (cψ ν).continuous fun j => continuous_const.smul (cV j ν).continuous]
        exact Finset.sum_congr rfl fun j _ => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, oV, mul_zero]
    have a3 : ∑ ν, ip (g ν) (Lam (g ν)) = ((∑ j, lb j / nb j * ‖cB φ j‖ ^ 2 : ℝ) : ℂ) := by
      have : ∀ ν, ip (g ν) (Lam (g ν)) = ∑ j, ∑ i, conj (γ i) * (γ j * lb j) * ip (VB i ν) (VB j ν) := fun ν => by
        have c : ip (g ν) (Lam (g ν)) = ip (g ν) (∑ j, (γ j * lb j) • VB j ν) := ip_congr_r (Lg ν)
        rw [c, ip_sum_r _ (cg ν).continuous fun j => continuous_const.smul (cV j ν).continuous]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ip_smul_r, ← ip_conj, ig (cV j ν).continuous, ← ip_conj 1 (VB j ν), ip_one_VB, map_zero, mul_zero, zero_add, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ip_conj]; ring
      simp only [this]
      rw [Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, VB_gram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have n0 : (nb j : ℂ) ≠ 0 := by exact_mod_cast (nb_pos j).ne'
      have : conj (cB φ j) * cB φ j = ((‖cB φ j‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hγ]
      rw [map_div₀, Complex.conj_ofReal]
      push_cast at this ⊢
      field_simp
      linear_combination (lb j : ℂ) * this
    have a4 : ((∑ ν, ad (φ ν) : ℝ) : ℂ) = ((∑ j, lb j / nb j * ‖cB φ j‖ ^ 2 + ∑ ν, ad (ψ ν) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [a1, Finset.sum_add_distrib]
      rw [a3, ← map_sum, a2, map_zero]; push_cast; ring
    exact Complex.ofReal_injective a4
  -- the pairing
  have cl := (vn_cont (lowP_mem 1 f)).continuous
  have pr : ∑ ν, ip (xc ν * f) (φ ν) = ∑ j, conj (ip (Yx 1 j) f) * (cA φ j + cB φ j) + ∑ ν, ip (xc ν * h) (ψ ν) := by
    have p1 : ∀ ν, ip (xc ν * f) (φ ν) = ∑ j, conj (ip (Yx 1 j) f) * ip (xc ν * Yx 1 j) (φ ν) + ip (xc ν * h) (φ ν) := fun ν => by
      have e : ip (xc ν * f) (φ ν) = ip (∑ j, ip (Yx 1 j) f • (xc ν * Yx 1 j) + xc ν * h) (φ ν) := integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [ef _ (sph_norm ω), lowP, Finset.sum_apply, mul_add, Finset.mul_sum]
        simp only [Pi.smul_apply, smul_eq_mul]
        congr 3
        exact Finset.sum_congr rfl fun j _ => by ring)
      have cj : ∀ j, Continuous (ip (Yx 1 j) f • (xc ν * Yx 1 j)) := fun j => continuous_const.smul ((cx ν).continuous.mul (cY j).continuous)
      have cs : Continuous (∑ j, ip (Yx 1 j) f • (xc ν * Yx 1 j)) := by
        have : (∑ j, ip (Yx 1 j) f • (xc ν * Yx 1 j)) = fun x => ∑ j, (ip (Yx 1 j) f • (xc ν * Yx 1 j)) x := by funext x; rw [Finset.sum_apply]
        rw [this]; exact continuous_finsetSum _ fun j _ => cj j
      rw [e, ip_add_l (cφ ν).continuous cs ((cx ν).continuous.mul ch.continuous), ip_sum_l _ (cφ ν).continuous cj]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
    have p2 : ∀ j, ∑ ν, ip (xc ν * Yx 1 j) (φ ν) = cA φ j + cB φ j := fun j => by
      rw [cA, cB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have e : xc ν * Yx 1 j = al j ν • 1 + VB j ν := by rw [VB]; abel
      rw [e, ip_add_l (cφ ν).continuous (continuous_const.smul co) (cV j ν).continuous]
      congr 1
      rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
    have p3 : ∑ ν, ip (xc ν * h) (g ν) = 0 := by
      have e : ∀ ν, ip (xc ν * h) (g ν) = ∑ j, γ j * ip (xc ν * h) (xc ν * Yx 1 j) := fun ν => by
        have o1 : ip (xc ν * h) 1 = 0 := by
          rw [← ip_xc, mul_one, ← ip_conj, oh _ (xc_mem ν), map_zero]
        rw [ig ((cx ν).continuous.mul ch.continuous), o1, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [VB, ip_sub_r ((cx ν).continuous.mul ch.continuous) ((cx ν).continuous.mul (cY j).continuous) (continuous_const.smul co), ip_smul_r, o1, mul_zero, sub_zero]
      simp only [e]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, ip_xc2 ch.continuous (cY j).continuous, ← ip_conj, oh _ ((harm 1).mem j), map_zero, mul_zero]
    have p4 : ∀ ν, ip (xc ν * h) (ψ ν) = ip (xc ν * h) (φ ν) - ip (xc ν * h) (g ν) := fun ν => ip_sub_r ((cx ν).continuous.mul ch.continuous) (cφ ν).continuous (cg ν).continuous
    simp only [p1, p4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [p3, sub_zero, Finset.sum_comm]
    simp only [← Finset.mul_sum, p2]
  have hi := ex_p_high ch oh cψ oψ (κ := κ) hB
  -- coefficients of degree two
  have c2 : ∑ j, ‖ip (Yx 2 j) h‖ ^ 2 = ∑ j ∈ univ.filter (fun j : Jx 2 => j.1.1 = 2), ‖ip (Yx 2 j) f‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have e : ip (Yx 2 j) f = ip (Yx 2 j) (lowP 1 f + h) := ip_congr_r fun x hx => ef x hx
      have cj := (vn_cont ((harm 2).mem j)).continuous
      have o1 : ip (Yx 2 j) (lowP 1 f) = 0 := by
        refine ip_low (N := 2) (l := 2) ((harm 2).mem j) (fun x hx => ?_) 1 (by norm_num) _ (lowP_mem 1 f)
        rw [(harm 2).ev j x hx, Lx, hj]; push_cast; ring
      rw [e, ip_add_r cj cl ch.continuous, o1, zero_add]
    · have : j.1.1 ≤ 1 := by have := j.1.2; omega
      rw [oh _ (vn_mono this (Yx_mem 2 j))]; simp
  rw [c2] at hi
  have nh : nq f - ∑ j, ‖ip (Yx 1 j) f‖ ^ 2 = nq h := by rw [nf]; ring
  rw [nh, pr, adφ, Complex.add_re, Complex.re_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e3 : ∑ j, B * (lb j / nb j) * ‖cB φ j‖ ^ 2 = B * ∑ j, lb j / nb j * ‖cB φ j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  linarith

end HR

#print axioms HR.bessel_p
#print axioms HR.ex_p
