import V_D
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### exchange with a full `p` shell, on a sphere -/

lemma Y1_const {j : Jx 1} (h : j.1.1 = 0) : ∃ c : ℂ, Yx 1 j = c • (1 : E3 → ℂ) := by
  rcases j with ⟨l, m | m⟩
  · have hl : l.1 = 0 := h
    have hm : m.1 = 0 := by have := m.2; omega
    refine ⟨((1 / Real.sqrt (2 * Real.pi * Im 0 (Pd 0 0) (Pd 0 0)) : ℝ) : ℂ), ?_⟩
    change Yp m.1 l.1 = _
    rw [hl, hm, Yp]
    congr 1
    funext x; simp [yf, zp, Pd, Leg.P]
  · have hl : l.1 = 0 := h
    exact absurd m.2 (by omega)

lemma Y1_lin {j : Jx 1} (h : j.1.1 ≠ 0) : ∃ u : Fin 3 → ℂ, Yx 1 j = ∑ i, u i • xc i := by
  have e0 : yf 0 (Pd 0 1) = xc 2 := by funext x; simp [yf, zp, Pd, Leg.P, xc]
  have e1 : yf 1 (Pd 1 1) = xc 0 + Complex.I • xc 1 := by funext x; simp [yf, zp, Pd, Leg.P, ww, xc]
  rcases j with ⟨l, m | m⟩
  · have hl : l.1 = 1 := by have h' : l.1 ≠ 0 := h; have := l.2; omega
    have hm : m.1 = 0 ∨ m.1 = 1 := by have := m.2; omega
    change ∃ u : Fin 3 → ℂ, Yp m.1 l.1 = _
    rw [hl]
    rcases hm with hm | hm
    · rw [hm, Yp, e0]
      exact ⟨![0, 0, _], by rw [Fin.sum_univ_three]; simp⟩
    · rw [hm, Yp, e1]
      exact ⟨![((1 / Real.sqrt (2 * Real.pi * Im 1 (Pd 1 1) (Pd 1 1)) : ℝ) : ℂ), ((1 / Real.sqrt (2 * Real.pi * Im 1 (Pd 1 1) (Pd 1 1)) : ℝ) : ℂ) * Complex.I, 0],
        by rw [Fin.sum_univ_three]; simp [smul_add, smul_smul]⟩
  · have hl : l.1 = 1 := by have := m.2; have := l.2; omega
    have hm : m.1 = 0 := by have := m.2; omega
    change ∃ u : Fin 3 → ℂ, (fun x => conj (Yp (m.1 + 1) l.1 x)) = _
    rw [hl, hm, Yp, e1]
    refine ⟨![((1 / Real.sqrt (2 * Real.pi * Im 1 (Pd 1 1) (Pd 1 1)) : ℝ) : ℂ), -((1 / Real.sqrt (2 * Real.pi * Im 1 (Pd 1 1) (Pd 1 1)) : ℝ) : ℂ) * Complex.I, 0], ?_⟩
    funext x
    rw [Fin.sum_univ_three]
    simp only [zero_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, xc, Matrix.cons_val, zero_mul, add_zero]
    ring

lemma La_one (p : Fin 3) : La p (1 : E3 → ℂ) = 0 := by
  have h : ∀ α x, pd (1 : E3 → ℂ) α x = 0 := fun α x => by
    have : (1 : E3 → ℂ) = fun _ => 1 := rfl
    unfold pd; rw [this]; simp
  funext x; simp [La, Lo, h]

lemma Lam_mul {m n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Vn m) (hg : g ∈ Vn n) (x : E3) :
    Lam (f * g) x = f x * Lam g x + g x * Lam f x - 2 * ∑ p, La p f x * La p g x := by
  have cf := vn_cont hf; have cg := vn_cont hg
  have cLf := fun p => vn_cont (La_mem p hf); have cLg := fun p => vn_cont (La_mem p hg)
  have h : ∀ p, La p (La p (f * g)) x = f x * La p (La p g) x + g x * La p (La p f) x + 2 * (La p f x * La p g x) := fun p => by
    rw [La_mul p cf cg, La_add p ((cLf p).mul cg) (cf.mul (cLg p)), La_mul p (cLf p) cg, La_mul p cf (cLg p)]
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  unfold Lam
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma Lam_xc (i : Fin 3) (x : E3) : Lam (xc i) x = 2 * xc i x := by
  have f : ∀ p : Fin 3, ∀ {g h : E3 → ℂ} {c : ℂ}, ContDiff ℝ 1 h → La p g = c • h → La p (La p g) x = c * La p h x := fun p {g h c} ch e => by
    rw [e, La_smul p c ch]; rfl
  have a := fun x => La_xc x
  have z : ∀ p, La p (0 : E3 → ℂ) x = 0 := fun p => by
    have := La_smul p 0 (xc_c1 0); rw [zero_smul, zero_smul] at this; rw [this]; rfl
  unfold Lam
  rw [Fin.sum_univ_three]
  obtain ⟨a0, a1, a2, b0, b1, b2, d0, d1, d2⟩ := a x
  fin_cases i
  · rw [f 0 (h := xc 1) (c := -1) (xc_c1 1) (funext fun x => by rw [(a x).1]; simp), f 1 (h := xc 2) (c := -1) (xc_c1 2) (funext fun x => by rw [(a x).2.2.2.1]; simp),
      show La 2 (xc 0) = 0 from funext fun x => (a x).2.2.2.2.2.2.1, z, a1, b2]
    change _ = 2 * xc 0 x; ring
  · rw [f 0 (h := xc 0) (c := 1) (xc_c1 0) (funext fun x => by rw [(a x).2.1]; simp), show La 1 (xc 1) = 0 from funext fun x => (a x).2.2.2.2.1,
      f 2 (h := xc 2) (c := -1) (xc_c1 2) (funext fun x => by rw [(a x).2.2.2.2.2.2.2.1]; simp), z, a0, d2]
    change _ = 2 * xc 1 x; ring
  · rw [show La 0 (xc 2) = 0 from funext fun x => (a x).2.2.1, f 1 (h := xc 0) (c := 1) (xc_c1 0) (funext fun x => by rw [(a x).2.2.2.2.2.1]; simp),
      f 2 (h := xc 1) (c := 1) (xc_c1 1) (funext fun x => by rw [(a x).2.2.2.2.2.2.2.2]; simp), z, b0, d1]
    change _ = 2 * xc 2 x; ring

lemma Lam_xx (ν i : Fin 3) {x : E3} (hx : ‖x‖ = 1) : Lam (xc ν * xc i) x = 6 * (xc ν x * xc i x) - 2 * (if ν = i then 1 else 0) := by
  rw [Lam_mul (xc_mem ν) (xc_mem i), Lam_xc, Lam_xc, Fin.sum_univ_three]
  have s := sph_sq hx
  obtain ⟨a0, a1, a2, b0, b1, b2, d0, d1, d2⟩ := La_xc x
  fin_cases ν <;> fin_cases i <;> simp [a0, a1, a2, b0, b1, b2, d0, d1, d2] <;> linear_combination (-2 : ℂ) * s

/-- mean value part -/
noncomputable def al (j : Jx 1) (ν : Fin 3) : ℂ := (1 / (4 * Real.pi) : ℂ) * ip (xc ν) (Yx 1 j)
/-- part without mean value -/
noncomputable def VB (j : Jx 1) (ν : Fin 3) : E3 → ℂ := xc ν * Yx 1 j - al j ν • 1
def lb (j : Jx 1) : ℝ := if j.1.1 = 0 then 2 else 6
noncomputable def nb (j : Jx 1) : ℝ := if j.1.1 = 0 then 1 else 2 / 3

lemma pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

lemma one_c1 : ContDiff ℝ 1 (1 : E3 → ℂ) := contDiff_const

lemma VB_mem (j : Jx 1) (ν : Fin 3) : VB j ν ∈ Vn 2 :=
  Submodule.sub_mem _ (vn_mul (xc_mem ν) ((harm 1).mem j)) (Submodule.smul_mem _ _ (one_mem 2))

lemma ip_one_VB (j : Jx 1) (ν : Fin 3) : ip 1 (VB j ν) = 0 := by
  have cY := (vn_cont ((harm 1).mem j)).continuous
  have co := one_c1.continuous
  rw [VB, ip_sub_r co ((xc_c1 ν).continuous.mul cY) (continuous_const.smul co), ip_smul_r, mom0, ip_xc, mul_one, al]
  have := pi0; field_simp; ring

lemma al_zero {j : Jx 1} (h : j.1.1 = 0) (ν : Fin 3) : al j ν = 0 := by
  obtain ⟨c, hc⟩ := Y1_const h
  rw [al, hc, ip_smul_r, ← ip_conj, mom1, map_zero, mul_zero, mul_zero]

lemma al_lin {j : Jx 1} {u : Fin 3 → ℂ} (hu : Yx 1 j = ∑ i, u i • xc i) (ν : Fin 3) : al j ν = u ν / 3 := by
  rw [al, hu, ip_sum_r _ (xc_c1 ν).continuous fun i => continuous_const.smul (xc_c1 i).continuous]
  simp only [ip_smul_r, mom2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have := pi0; field_simp

lemma al_gram (i j : Jx 1) : 4 * Real.pi * ∑ ν, conj (al i ν) * al j ν = if i = j then ((1 - nb j : ℝ) : ℂ) else 0 := by
  by_cases hi : i.1.1 = 0
  · simp only [al_zero hi, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    split_ifs with hij
    · rw [← hij, nb, if_pos hi]; simp
    · rfl
  by_cases hj : j.1.1 = 0
  · simp only [al_zero hj, mul_zero, Finset.sum_const_zero]
    rw [if_neg fun h => hi (h ▸ hj)]
  obtain ⟨u, hu⟩ := Y1_lin hi
  obtain ⟨v, hv⟩ := Y1_lin hj
  have o := (harm 1).on i j
  have cx := fun i => (xc_c1 i).continuous
  have cv : Continuous (∑ k, v k • xc k) := hv ▸ (vn_cont ((harm 1).mem j)).continuous
  rw [hu, hv, ip_sum_l _ cv fun i => continuous_const.smul (cx i)] at o
  have e : ∀ k, ip (u k • xc k) (∑ k, v k • xc k) = 4 * Real.pi / 3 * (conj (u k) * v k) := fun k => by
    rw [← ip_conj, ip_smul_r, map_mul, ip_conj, ip_sum_r _ (cx k) fun i => continuous_const.smul (cx i)]
    simp only [ip_smul_r, mom2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  simp only [e, ← Finset.mul_sum] at o
  have e2 : ∑ ν, conj (al i ν) * al j ν = 1 / 9 * ∑ k, conj (u k) * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [al_lin hu, al_lin hv, map_div₀]; simp; ring
  rw [e2]
  have e3 : nb j = 2 / 3 := by rw [nb, if_neg hj]
  rw [e3]
  split_ifs at o ⊢ with hij
  · push_cast; linear_combination (1 / 3 : ℂ) * o
  · linear_combination (1 / 3 : ℂ) * o

lemma VB_gram (i j : Jx 1) : ∑ ν, ip (VB i ν) (VB j ν) = if i = j then ((nb j : ℝ) : ℂ) else 0 := by
  have cY := fun j => (vn_cont ((harm 1).mem j)).continuous
  have cx := fun i => (xc_c1 i).continuous
  have co := one_c1.continuous
  have cV := fun j ν => (vn_cont (VB_mem j ν)).continuous
  have e : ∀ ν, ip (VB i ν) (VB j ν) = ip (xc ν * Yx 1 i) (xc ν * Yx 1 j) - 4 * Real.pi * (conj (al i ν) * al j ν) := fun ν => by
    have a : ip (VB i ν) (VB j ν) = ip (VB i ν) (xc ν * Yx 1 j) - ip (VB i ν) (al j ν • 1) := by
      conv_lhs => rw [VB.eq_1 j ν]
      rw [ip_sub_r (cV i ν) ((cx ν).mul (cY j)) (continuous_const.smul co)]
    have b : ip (VB i ν) 1 = 0 := by rw [← ip_conj, ip_one_VB, map_zero]
    have c : ip (VB i ν) (xc ν * Yx 1 j) = ip (xc ν * Yx 1 i) (xc ν * Yx 1 j) - conj (al i ν) * ip 1 (xc ν * Yx 1 j) := by
      rw [← ip_conj, VB, ip_sub_r ((cx ν).mul (cY j)) ((cx ν).mul (cY i)) (continuous_const.smul co), ip_smul_r, map_sub, map_mul, ip_conj, ip_conj]
    have d : ip 1 (xc ν * Yx 1 j) = 4 * Real.pi * al j ν := by
      rw [ip_xc, mul_one, al]; have := pi0; field_simp
    rw [a, ip_smul_r, b, c, d]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [ip_xc2 (cY i) (cY j), al_gram, (harm 1).on i j]
  split_ifs <;> push_cast <;> ring

lemma VB_lam (j : Jx 1) (ν : Fin 3) {x : E3} (hx : ‖x‖ = 1) : Lam (VB j ν) x = (lb j : ℂ) * VB j ν x := by
  by_cases h : j.1.1 = 0
  · obtain ⟨c, hc⟩ := Y1_const h
    have e : VB j ν = c • xc ν := by
      rw [VB, al_zero h, hc]; funext x; simp; ring
    rw [e, Lam_smul c (xc_mem ν), Lam_xc, lb, if_pos h]
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · obtain ⟨u, hu⟩ := Y1_lin h
    have mx : ∀ i, u i • (xc ν * xc i) ∈ Vn 2 := fun i => Submodule.smul_mem _ _ (vn_mul (xc_mem ν) (xc_mem i))
    have e : VB j ν = ∑ i, u i • (xc ν * xc i) + (-(u ν / 3)) • 1 := by
      rw [VB, al_lin hu, hu, Finset.mul_sum]
      simp only [mul_smul_comm, neg_smul]; abel
    have L1 : Lam (1 : E3 → ℂ) x = 0 := by
      unfold Lam
      simp only [La_one]
      have : ∀ p, La p (0 : E3 → ℂ) x = 0 := fun p => by
        have := La_smul p 0 (xc_c1 0); rw [zero_smul, zero_smul] at this; rw [this]; rfl
      simp [this]
    rw [e, Lam_add (Submodule.sum_mem _ fun i _ => mx i) (Submodule.smul_mem _ _ (one_mem 2)), Lam_smul _ (one_mem 2), L1, Lam_sum _ mx, lb, if_neg h]
    simp only [Lam_smul _ (vn_mul (xc_mem ν) (xc_mem _)), Lam_xx ν _ hx, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    rw [mul_add, Finset.mul_sum]
    have : ∀ i, u i * (6 * (xc ν x * xc i x)) = 6 * (u i * (xc ν x * xc i x)) := fun i => by ring
    simp only [this]; ring

end HR

#print axioms HR.VB_lam
#print axioms HR.VB_gram
