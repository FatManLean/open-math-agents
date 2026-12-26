import V_A
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### lower bound for a zonal potential on the sphere: low degrees exactly, high degrees by the spectral gap -/

/-- sector of a harmonic -/
def sec (L : ℕ) : Jx L → ℤ
  | ⟨_, Sum.inl m⟩ => (m.1 : ℤ)
  | ⟨_, Sum.inr m⟩ => -((m.1 : ℤ) + 1)

lemma gz_cont {g : ℝ → ℝ} (cg : Continuous g) : Continuous (gz g) :=
  Complex.continuous_ofReal.comp (cg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

/-- it is enough to test zonal functions on polynomials -/
lemma gz_test {F : E3 → ℂ} (cF : Continuous F) (h : ∀ p : Polynomial ℝ, ∫ ω : sphere (0 : E3) 1, zp p ω.1 * F ω.1 ∂sg = 0) {g : ℝ → ℝ} (cg : Continuous g) :
    ∫ ω : sphere (0 : E3) 1, gz g ω.1 * F ω.1 ∂sg = 0 := by
  choose p hp using approx_poly (cg.continuousOn (s := Icc (-1 : ℝ) 1))
  have l1 : Tendsto (fun n => ∫ ω : sphere (0 : E3) 1, zp (p n) ω.1 * F ω.1 ∂sg) atTop (𝓝 (∫ ω : sphere (0 : E3) 1, gz g ω.1 * F ω.1 ∂sg)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.continuousOn (s := Icc (-1 : ℝ) 1))
    refine tendsto_integral_of_dominated_convergence (fun ω => (B + 1) * ‖F ω.1‖)
      (fun n => (((vn_cont (zp_mem (p n))).continuous.mul cF).comp continuous_subtype_val).aestronglyMeasurable)
      ((sg_int' cF.norm).const_mul _) (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have a := hp n _ (z_mem (sphn ω)); have b := hB _ (z_mem (sphn ω))
      have c : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [zp, Complex.norm_real, Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at b
      have := abs_sub_abs_le_abs_sub ((p n).eval (ω.1 2)) (g (ω.1 2))
      linarith
    · refine Tendsto.mul_const _ ?_
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hp n _ (z_mem (sphn ω))).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [h] at l1
  exact (tendsto_nhds_unique l1 tendsto_const_nhds)

lemma zp_yf (p : Polynomial ℝ) (m : ℕ) (q : Polynomial ℝ) : zp p * yf m q = yf m (p * q) := by
  funext x; simp only [yf, zp, Pi.mul_apply, Polynomial.eval_mul]; push_cast; ring

/-- different sectors are orthogonal, also with zonal weights -/
lemma sec_orth {L : ℕ} {i j : Jx L} (h : sec L i ≠ sec L j) {g : ℝ → ℝ} (cg : Continuous g) : ip (Yx L i) (gz g * Yx L j) = 0 := by
  have cY := fun j => (vn_cont ((harm L).mem j)).continuous
  have e : ∀ G : E3 → ℂ, ip (Yx L i) (G * Yx L j) = ∫ ω : sphere (0 : E3) 1, G ω.1 * (conj (Yx L i ω.1) * Yx L j ω.1) ∂sg := fun G =>
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  rw [e]
  refine gz_test (F := fun x => conj (Yx L i x) * Yx L j x) ((Complex.continuous_conj.comp (cY i)).mul (cY j)) (fun p => ?_) cg
  rw [← e]
  have sm : ∀ (c : ℂ) (f g : E3 → ℂ), ip (c • f) g = conj c * ip f g := fun c f g => by rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
  -- in terms of the unnormalised functions
  have n1 : ∀ m l, zp p * Yp m l = ((1 / Real.sqrt (2 * Real.pi * Im m (Pd m l) (Pd m l)) : ℝ) : ℂ) • yf m (p * Pd m l) := fun m l => by
    rw [Yp, mul_smul_comm, zp_yf]
  have n2 : ∀ m l, (zp p * fun x => conj (Yp m l x)) = fun x => conj ((((1 / Real.sqrt (2 * Real.pi * Im m (Pd m l) (Pd m l)) : ℝ) : ℂ) • yf m (p * Pd m l)) x) := fun m l => by
    rw [← n1]; funext x; simp only [Pi.mul_apply, map_mul, zp, Complex.conj_ofReal]
  rcases i with ⟨k, m | m⟩ <;> rcases j with ⟨l, n | n⟩
  · have hne : m.1 ≠ n.1 := fun hc => h (by simp only [sec, hc])
    change ip (Yp m.1 k.1) (zp p * Yp n.1 l.1) = 0
    rw [n1, ip_smul_r, Yp, sm, ip_yf_ne hne, mul_zero, mul_zero]
  · change ip (Yp m.1 k.1) (zp p * fun x => conj (Yp (n.1 + 1) l.1 x)) = 0
    rw [n2, ← ip_conj, Yp, ip_smul_r]
    have : (fun x => conj ((((1 / Real.sqrt (2 * Real.pi * Im (n.1 + 1) (Pd (n.1 + 1) l.1) (Pd (n.1 + 1) l.1)) : ℝ) : ℂ) • yf (n.1 + 1) (p * Pd (n.1 + 1) l.1)) x)) =
        ((1 / Real.sqrt (2 * Real.pi * Im (n.1 + 1) (Pd (n.1 + 1) l.1) (Pd (n.1 + 1) l.1)) : ℝ) : ℂ) • fun x => conj (yf (n.1 + 1) (p * Pd (n.1 + 1) l.1) x) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [this, sm, ip_yf_conj (by omega), mul_zero, mul_zero, map_zero]
  · change ip (fun x => conj (Yp (m.1 + 1) k.1 x)) (zp p * Yp n.1 l.1) = 0
    have : (fun x => conj (Yp (m.1 + 1) k.1 x)) =
        ((1 / Real.sqrt (2 * Real.pi * Im (m.1 + 1) (Pd (m.1 + 1) k.1) (Pd (m.1 + 1) k.1)) : ℝ) : ℂ) • fun x => conj (yf (m.1 + 1) (Pd (m.1 + 1) k.1) x) := by
      funext x; simp only [Yp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [n1, ip_smul_r, this, sm, ip_yf_conj (by omega), mul_zero, mul_zero]
  · have hne : m.1 + 1 ≠ n.1 + 1 := fun hc => h (by
      have : m.1 = n.1 := by omega
      simp only [sec, this])
    change ip (fun x => conj (Yp (m.1 + 1) k.1 x)) (zp p * fun x => conj (Yp (n.1 + 1) l.1 x)) = 0
    rw [n2, ip_conj2, ip_smul_r, Yp, sm, ip_yf_ne hne, mul_zero, mul_zero, map_zero]

lemma ip_sum_l {ι : Type*} (s : Finset ι) {f : E3 → ℂ} {g : ι → E3 → ℂ} (cf : Continuous f) (cg : ∀ i, Continuous (g i)) :
    ip (∑ i ∈ s, g i) f = ∑ i ∈ s, ip (g i) f := by
  rw [← ip_conj, ip_sum_r s cf cg, map_sum]
  exact Finset.sum_congr rfl fun i _ => ip_conj _ _

/-- the squared norm of a sum of blocks that are mutually orthogonal -/
lemma nq_block {J : Type} [Fintype J] {S : J → ℤ} {d : J → E3 → ℂ} (cd : ∀ j, Continuous (d j)) (o : ∀ i j, S i ≠ S j → ip (d i) (d j) = 0) :
    nq (∑ j, d j) = ∑ s ∈ univ.image S, nq (∑ j ∈ univ.filter fun j => S j = s, d j) := by
  classical
  have cs : ∀ t : Finset J, Continuous (∑ j ∈ t, d j) := fun t => by
    have : (∑ j ∈ t, d j) = fun x => ∑ j ∈ t, d j x := by funext x; rw [Finset.sum_apply]
    rw [this]; exact continuous_finsetSum _ fun j _ => cd j
  have ex : ∀ t : Finset J, ((nq (∑ j ∈ t, d j) : ℝ) : ℂ) = ∑ i ∈ t, ∑ j ∈ t, ip (d i) (d j) := fun t => by
    rw [← ip_self, ip_sum_l t (cs t) cd]
    exact Finset.sum_congr rfl fun i _ => ip_sum_r t (cd i) cd
  have key : ((nq (∑ j, d j) : ℝ) : ℂ) = ((∑ s ∈ univ.image S, nq (∑ j ∈ univ.filter fun j => S j = s, d j) : ℝ) : ℂ) := by
    rw [ex univ, Complex.ofReal_sum]
    simp only [ex]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image S) (g := S) (fun i _ => Finset.mem_image_of_mem S (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact o i j fun hc => hj (hc ▸ (Finset.mem_filter.1 hi).2)
  exact Complex.ofReal_injective key

/-- weighted Cauchy-Schwarz inequality -/
lemma nq_cs {J : Type} (t : Finset J) {a : J → ℂ} {h : J → E3 → ℂ} (ch : ∀ j, Continuous (h j)) {E b : J → ℝ} (hb : ∀ j, 0 < b j) (hE : ∀ j, nq (h j) ≤ E j) :
    nq (∑ j ∈ t, a j • h j) ≤ (∑ j ∈ t, E j / b j) * ∑ j ∈ t, b j * ‖a j‖ ^ 2 := by
  have pt : ∀ x, ‖(∑ j ∈ t, a j • h j) x‖ ^ 2 ≤ ∑ j ∈ t, (∑ j ∈ t, b j * ‖a j‖ ^ 2) * ((b j)⁻¹ * ‖h j x‖ ^ 2) := by
    intro x
    rw [Finset.sum_apply, ← Finset.mul_sum]
    have h1 : ‖∑ j ∈ t, (a j • h j) x‖ ≤ ∑ j ∈ t, (√(b j) * ‖a j‖) * ((√(b j))⁻¹ * ‖h j x‖) := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      have := (Real.sqrt_pos.2 (hb j)).ne'
      field_simp))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq t (fun j => √(b j) * ‖a j‖) fun j => (√(b j))⁻¹ * ‖h j x‖
    refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans (le_of_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hb j).le]
    · exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, inv_pow, Real.sq_sqrt (hb j).le]
  have cs : Continuous (∑ j ∈ t, a j • h j) := by
    have : (∑ j ∈ t, a j • h j) = fun x => ∑ j ∈ t, a j * h j x := by funext x; rw [Finset.sum_apply]; rfl
    rw [this]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (ch j)
  have ij : ∀ j, Integrable (fun ω : sphere (0 : E3) 1 => (∑ j ∈ t, b j * ‖a j‖ ^ 2) * ((b j)⁻¹ * ‖h j ω.1‖ ^ 2)) sg := fun j =>
    ((sg_int' ((ch j).norm.pow 2)).const_mul _).const_mul _
  have i := integral_mono (sg_int' (cs.norm.pow 2)) (integrable_finsetSum t fun j _ => ij j) fun ω => pt ω.1
  refine (show nq _ ≤ _ from i).trans ?_
  rw [integral_finsetSum _ fun j _ => ij j]
  simp only [integral_const_mul]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (sq_nonneg _))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hE j) (inv_nonneg.2 (hb j).le)

lemma gz_mul_ip (g : ℝ → ℝ) (f h : E3 → ℂ) : ip f (gz g * h) = ip (gz g * f) h :=
  integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, map_mul, gz, Complex.conj_ofReal]; ring)

lemma nw_ip {g : ℝ → ℝ} (f : E3 → ℂ) : ((nw g f : ℝ) : ℂ) = ip f (gz g * f) := by
  unfold nw ip
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, gz]
  have : conj (f ω.1) * f ω.1 = ((‖f ω.1‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at this ⊢
  linear_combination (-(g (ω.1 2)) : ℂ) * this

/-- matrix elements of a zonal function -/
noncomputable def me (L : ℕ) (g : ℝ → ℝ) (i j : Jx L) : ℂ := ip (Yx L i) (gz g * Yx L j)

/-- **lower bound of the potential energy on a sphere** -/
theorem sph_pot {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {g : ℝ → ℝ} (cg : Continuous g) {A α β W G : ℝ}
    (hα : α ≤ A) (tail : ∀ h : E3 → ℂ, ContDiff ℝ 1 h → HasCompactSupport h → nw g h ≤ α * ad h + β * nq h)
    (hG : 0 < G) (hG' : G ≤ (A - α) * ((L + 1) * (L + 2)) + W - β)
    {b : Jx L → ℝ} (hb : ∀ j, 0 < b j) {E : Jx L → ℝ} (hE : ∀ j, ∃ q : Polynomial ℝ, q.natDegree + j.1.1 ≤ L ∧
      (2 * j.1.1 + 1) / 2 * ∫ z in (-1 : ℝ)..1, (g z - q.eval z) ^ 2 ≤ E j)
    (hs : ∀ s, ∑ j ∈ univ.filter (fun j => sec L j = s), E j / b j ≤ G) :
    ∑ j, (A * Lx L j + W - b j) * ‖ip (Yx L j) f‖ ^ 2 - (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re ≤
      A * ad f + W * nq f - nw g f := by
  obtain ⟨s1, s2, o, gp⟩ := low_split (L := L) cf sf
  have cY := fun j => (vn_cont ((harm L).mem j)).continuous
  have ml := lowP_mem L f
  have cl := (vn_cont ml).continuous
  have ch1 := hiP_c1 (L := L) cf
  have ch := ch1.continuous
  have sh := hiP_supp (L := L) (f := f) sf
  have cz := gz_cont cg
  set c : Jx L → ℂ := fun j => ip (Yx L j) f with hc
  set h := hiP L f with hh
  have csm : ∀ (r : Jx L → ℂ) (F : Jx L → E3 → ℂ), (∀ j, Continuous (F j)) → Continuous (∑ j, r j • F j) := fun r F hF => by
    have : (∑ j, r j • F j) = fun x => ∑ j, r j * F j x := by funext x; rw [Finset.sum_apply]; rfl
    rw [this]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (hF j)
  -- expansion of the potential energy
  have ex : nw g f = (∑ i, ∑ j, conj (c i) * c j * me L g i j).re + 2 * (ip (gz g * lowP L f) h).re + nw g h := by
    have e0 : nw g f = nw g (lowP L f + h) := integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Pi.add_apply]; rw [hiP_eq (L := L) (f := f) (sph_norm ω)])
    have e1 : ((nw g (lowP L f + h) : ℝ) : ℂ) = ip (lowP L f) (gz g * lowP L f) + (ip (gz g * lowP L f) h + conj (ip (gz g * lowP L f) h)) + ((nw g h : ℝ) : ℂ) := by
      rw [nw_ip, nw_ip, mul_add, ip_add_r (cl.add ch) (cz.mul cl) (cz.mul ch), ip_add_l (cz.mul cl) cl ch, ip_add_l (cz.mul ch) cl ch, gz_mul_ip g (lowP L f) h,
        ← ip_conj (gz g * lowP L f) h]
      ring
    have e2 : ip (lowP L f) (gz g * lowP L f) = ∑ i, ∑ j, conj (c i) * c j * me L g i j := by
      have a1 : gz g * lowP L f = ∑ j, c j • (gz g * Yx L j) := by
        unfold lowP; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
      have a2 : lowP L f = ∑ i, c i • Yx L i := rfl
      rw [a1, ip_sum_r _ cl fun j => continuous_const.smul (cz.mul (cY j)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_smul_r, a2, ip_sum_l _ (cz.mul (cY j)) fun i => continuous_const.smul (cY i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
      unfold me; ring
    have := congrArg Complex.re e1
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_re, e2] at this
    rw [e0, this]; ring
  -- coupling
  choose q hq1 hq2 using hE
  let d : Jx L → E3 → ℂ := fun j => gz (fun z => g z - (q j).eval z) * Yx L j
  have cgd : ∀ j, Continuous fun z => g z - (q j).eval z := fun j => cg.sub (q j).continuous
  have cd : ∀ j, Continuous (d j) := fun j => (gz_cont (cgd j)).mul (cY j)
  have cpl : ip (gz g * lowP L f) h = ip (∑ j, c j • d j) h := by
    have a1 : gz g * lowP L f = ∑ j, c j • d j + ∑ j, c j • (zp (q j) * Yx L j) := by
      funext x
      simp only [lowP, d, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, gz, zp]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    have m1 : (∑ j, c j • (zp (q j) * Yx L j)) ∈ Vn L := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (vn_mono (hq1 j) (vn_mul (zp_mem (q j)) (Yx_mem L j)))
    rw [a1, ip_add_l ch (csm _ _ cd) (vn_cont m1).continuous, o _ m1, add_zero]
  have orth : ∀ i j, sec L i ≠ sec L j → ip (c i • d i) (c j • d j) = 0 := fun i j hij => by
    have a1 : ip (d i) (d j) = 0 := by
      have : ip (d i) (d j) = ip (Yx L i) (gz (fun z => (g z - (q i).eval z) * (g z - (q j).eval z)) * Yx L j) :=
        integral_congr_ae (Eventually.of_forall fun ω => by simp only [d, Pi.mul_apply, map_mul, gz, Complex.conj_ofReal]; push_cast; ring)
      rw [this]; exact sec_orth hij ((cgd i).mul (cgd j))
    rw [ip_smul_r, ← ip_conj, ip_smul_r, map_mul, ip_conj, a1, mul_zero, mul_zero]
  have nd : ∀ j, nq (d j) ≤ E j := fun j => (nq_gz_mul (cgd j) j).trans (hq2 j)
  have nD : nq (∑ j, c j • d j) ≤ G * ∑ j, b j * ‖c j‖ ^ 2 := by
    rw [nq_block (S := sec L) (fun j => continuous_const.smul (cd j)) orth,
      ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (sec L)) (g := sec L) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => (nq_cs _ cd hb nd).trans ?_
    exact mul_le_mul_of_nonneg_right (hs s) (Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (sq_nonneg _))
  have nh := nq_nn h
  have cs := cs_sph (csm c d cd) ch
  have cb : -2 * (ip (gz g * lowP L f) h).re ≥ -(∑ j, b j * ‖c j‖ ^ 2) - G * nq h := by
    rw [cpl]
    set x := ‖ip (∑ j, c j • d j) h‖ with hx
    have x0 : 0 ≤ x := norm_nonneg _
    have rx : (ip (∑ j, c j • d j) h).re ≤ x := Complex.re_le_norm _
    set S := ∑ j, b j * ‖c j‖ ^ 2 with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (sq_nonneg _)
    have x2 : x ^ 2 ≤ S * (G * nq h) := cs.trans ((mul_le_mul_of_nonneg_right nD nh).trans (le_of_eq (by ring)))
    have Gn : 0 ≤ G * nq h := mul_nonneg hG.le nh
    have : 2 * x ≤ S + G * nq h := by
      have : (2 * x) ^ 2 ≤ (S + G * nq h) ^ 2 := by nlinarith [sq_nonneg (S - G * nq h)]
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    linarith
  have tl := tail h ch1 sh
  have gg : G * nq h ≤ ((A - α) * ((L + 1) * (L + 2)) + W - β) * nq h := mul_le_mul_of_nonneg_right hG' nh
  have g2 := mul_le_mul_of_nonneg_left gp (sub_nonneg.2 hα)
  have fin : ∑ j, (A * Lx L j + W - b j) * ‖c j‖ ^ 2 = A * ∑ j, Lx L j * ‖c j‖ ^ 2 + W * ∑ j, ‖c j‖ ^ 2 - ∑ j, b j * ‖c j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ex, s1, s2, fin]
  nlinarith

/-- version near the singular radius: the coupling is estimated inside the potential itself -/
theorem sph_pot1 {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ z, 0 ≤ g z) {A α β W θ : ℝ} (hθ : 0 < θ)
    (hα : (1 + 1 / θ) * α ≤ A) (tail : ∀ h : E3 → ℂ, ContDiff ℝ 1 h → HasCompactSupport h → nw g h ≤ α * ad h + β * nq h)
    (hG : 0 ≤ (A - (1 + 1 / θ) * α) * ((L + 1) * (L + 2)) + W - (1 + 1 / θ) * β) :
    ∑ j, (A * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 - (1 + θ) * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re ≤ A * ad f + W * nq f - nw g f := by
  obtain ⟨s1, s2, o, gp⟩ := low_split (L := L) cf sf
  have cY := fun j => (vn_cont ((harm L).mem j)).continuous
  have cl := (vn_cont (lowP_mem L f)).continuous
  have ch1 := hiP_c1 (L := L) cf
  have ch := ch1.continuous
  have sh := hiP_supp (L := L) (f := f) sf
  have cz := gz_cont cg
  set h := hiP L f with hh
  have e2 : (nw g (lowP L f) : ℝ) = (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re := by
    have e : ip (lowP L f) (gz g * lowP L f) = ∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j := by
      have a1 : gz g * lowP L f = ∑ j, ip (Yx L j) f • (gz g * Yx L j) := by
        unfold lowP; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
      have a2 : lowP L f = ∑ i, ip (Yx L i) f • Yx L i := rfl
      rw [a1, ip_sum_r _ cl fun j => continuous_const.smul (cz.mul (cY j)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_smul_r, a2, ip_sum_l _ (cz.mul (cY j)) fun i => continuous_const.smul (cY i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ip_conj, ip_smul_r, map_mul, ip_conj]
      unfold me; ring
    have := congrArg Complex.re ((nw_ip (g := g) (lowP L f)).trans e)
    rwa [Complex.ofReal_re] at this
  have yo : nw g f ≤ (1 + θ) * nw g (lowP L f) + (1 + 1 / θ) * nw g h := by
    have i1 := nw_int cg cl; have i2 := nw_int cg ch; have i0 := nw_int cg cf.continuous
    have e : (1 + θ) * nw g (lowP L f) + (1 + 1 / θ) * nw g h = ∫ ω : sphere (0 : E3) 1, ((1 + θ) * (g (ω.1 2) * ‖lowP L f ω.1‖ ^ 2) + (1 + 1 / θ) * (g (ω.1 2) * ‖h ω.1‖ ^ 2)) ∂sg := by
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]; rfl
    rw [e]
    refine integral_mono i0 ((i1.const_mul _).add (i2.const_mul _)) fun ω => ?_
    simp only
    rw [hiP_eq (L := L) (f := f) (sph_norm ω)]
    have n1 := norm_add_le (lowP L f ω.1) (h ω.1)
    set x := ‖lowP L f ω.1‖; set y := ‖h ω.1‖
    have x0 : 0 ≤ x := norm_nonneg _
    have y0 : 0 ≤ y := norm_nonneg _
    have k : (x + y) ^ 2 ≤ (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 := by
      have : (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 - (x + y) ^ 2 = 1 / θ * (θ * x - y) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / θ) (sq_nonneg (θ * x - y))]
    have := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) n1 2).trans k) (g0 (ω.1 2))
    linarith
  have tl := mul_le_mul_of_nonneg_left (tail h ch1 sh) (by positivity : 0 ≤ 1 + 1 / θ)
  have nh := nq_nn h
  have g2 := mul_le_mul_of_nonneg_left gp (sub_nonneg.2 hα)
  have g3 := mul_nonneg hG nh
  have fin : ∑ j, (A * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 = A * ∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 + W * ∑ j, ‖ip (Yx L j) f‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← e2, s1, s2, fin]
  nlinarith

end HR

#print axioms HR.sph_pot
#print axioms HR.sph_pot1
