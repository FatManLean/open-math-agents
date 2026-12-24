import W_H
open MeasureTheory Set Real
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HF

/-- normalisation constant -/
noncomputable def cst (N : ℚ) : ℝ := 1 / √(4 * π * N)
lemma cst_sq {N : ℚ} (h : 0 < N) : cst N ^ 2 = 1 / (4 * π) * (N : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  unfold cst
  rw [div_pow, sq_sqrt (by positivity)]
  field_simp

noncomputable def orb (A B P : List T1) (cA cB cP : ℝ) : Fin 5 → E3 → ℝ :=
  ![fun x => cA * ev A ‖x‖, fun x => cB * ev B ‖x‖, fun x => cP * (x 0 * ev P ‖x‖),
    fun x => cP * (x 1 * ev P ‖x‖), fun x => cP * (x 2 * ev P ‖x‖)]
noncomputable def gs (A : List T1) (c : ℝ) (α : Fin 3) (x : E3) : ℝ := c * (ev (derL A) ‖x‖ * (x α / ‖x‖))
noncomputable def gp (P : List T1) (c : ℝ) (m : Fin 3) (α : Fin 3) (x : E3) : ℝ :=
  c * ((if α = m then ev P ‖x‖ else 0) + x m * (ev (derL P) ‖x‖ * (x α / ‖x‖)))
noncomputable def gorb (A B P : List T1) (cA cB cP : ℝ) : Fin 5 → Fin 3 → E3 → ℝ :=
  ![gs A cA, gs B cB, gp P cP 0, gp P cP 1, gp P cP 2]

lemma orb_h1 {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) (cA cB cP : ℝ) (k : Fin 5) :
    IsH1 (fun x => ((orb A B P cA cB cP k x : ℝ) : ℂ)) (fun α x => ((gorb A B P cA cB cP k α x : ℝ) : ℂ)) := by
  have hs : ∀ (A : List T1) (_ : PosL A) (_ : Pow0 A) (c : ℝ),
      IsH1 (fun x : E3 => ((c * ev A ‖x‖ : ℝ) : ℂ)) (fun α x => ((gs A c α x : ℝ) : ℂ)) := fun A h z c =>
    weak_congr (h1_smul (s_h1 A h z) (c : ℂ)) (fun x => Complex.ofReal_mul _ _) (fun α x => Complex.ofReal_mul _ _)
  have hp : ∀ (m : Fin 3) (c : ℝ),
      IsH1 (fun x : E3 => ((c * (x m * ev P ‖x‖) : ℝ) : ℂ)) (fun α x => ((gp P c m α x : ℝ) : ℂ)) := fun m c =>
    weak_congr (h1_smul (p_h1 P hP zP m) (c : ℂ)) (fun x => Complex.ofReal_mul _ _) (fun α x => Complex.ofReal_mul _ _)
  fin_cases k
  · exact hs A hA zA cA
  · exact hs B hB zB cB
  · exact hp 0 cP
  · exact hp 1 cP
  · exact hp 2 cP

/-- `Ra F v`: the one-electron integrand `F` is integrable with integral `v` -/
def Ra (F : E3 → ℝ) (v : ℝ) : Prop := Integrable F ∧ ∫ x, F x = v
lemma Ra.add {F G : E3 → ℝ} {v w : ℝ} (h : Ra F v) (k : Ra G w) : Ra (fun z => F z + G z) (v + w) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩
lemma Ra.smul {F : E3 → ℝ} {v : ℝ} (c : ℝ) (h : Ra F v) : Ra (fun z => c * F z) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

lemma orth {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np)
    (e1 : N1 = I1 (shL 2 (comb (mulL A A)))) (e2 : N2 = I1 (shL 2 (comb (mulL B B))))
    (ep : Np = I1 (shL 4 (comb (mulL P P))) / 3) (e12 : I1 (shL 2 (mulL A B)) = 0) (k l : Fin 5) :
    ∫ x, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) l x =
      if k = l then 1 else 0 := by
  have q1 : (0 : ℝ) < N1 := by exact_mod_cast p1
  have q2 : (0 : ℝ) < N2 := by exact_mod_cast p2
  have qp : (0 : ℝ) < Np := by exact_mod_cast pp
  have ns : ∀ (A : List T1) (_ : PosL A) (N : ℚ) (_ : 0 < N) (_ : N = I1 (shL 2 (comb (mulL A A)))),
      ∫ x : E3, cst N * ev A ‖x‖ * (cst N * ev A ‖x‖) = 1 := by
    intro A hA N p e
    have q : (0 : ℝ) < N := by exact_mod_cast p
    have h := (rad (comb (mulL A A)) (pos_comb (pos_mulL hA hA))).2
    rw [← e] at h
    have e3 : ∀ x : E3, cst N * ev A ‖x‖ * (cst N * ev A ‖x‖) = cst N ^ 2 * ev (comb (mulL A A)) ‖x‖ := by
      intro x; rw [ev_comb, ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h, cst_sq p]
    field_simp
  have nA := ns A hA N1 p1 e1
  have nB := ns B hB N2 p2 e2
  have oAB : ∫ x : E3, cst N1 * ev A ‖x‖ * (cst N2 * ev B ‖x‖) = 0 := by
    have h := (rad (mulL A B) (pos_mulL hA hB)).2
    rw [e12] at h
    have e3 : ∀ x : E3, cst N1 * ev A ‖x‖ * (cst N2 * ev B ‖x‖) = cst N1 * cst N2 * ev (mulL A B) ‖x‖ := by
      intro x; rw [ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h]
    simp
  have oBA : ∫ x : E3, cst N2 * ev B ‖x‖ * (cst N1 * ev A ‖x‖) = 0 := by
    rw [← oAB]; congr 1; funext x; ring
  have sp : ∀ (Q : List T1) (c : ℝ) (m : Fin 3), ∫ x : E3, c * ev Q ‖x‖ * (cst Np * (x m * ev P ‖x‖)) = 0 := by
    intro Q c m
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, if_pos rfl]; ring
  have ps : ∀ (Q : List T1) (c : ℝ) (m : Fin 3), ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (c * ev Q ‖x‖) = 0 := by
    intro Q c m
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, if_pos rfl]; ring
  have pq : ∀ m n : Fin 3, m ≠ n →
      ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x n * ev P ‖x‖)) = 0 := by
    intro m n hmn
    refine odd_zero m _ fun x => ?_
    rw [LinearIsometryEquiv.norm_map, refl_apply, refl_apply, if_pos rfl, if_neg hmn.symm]; ring
  have nP : ∀ m : Fin 3, ∫ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x m * ev P ‖x‖)) = 1 := by
    intro m
    have h := (coord_sq (comb (mulL P P)) (pos_comb (pos_mulL hP hP)) m).2
    rw [← ep] at h
    have e3 : ∀ x : E3, cst Np * (x m * ev P ‖x‖) * (cst Np * (x m * ev P ‖x‖)) =
        cst Np ^ 2 * (x m ^ 2 * ev (comb (mulL P P)) ‖x‖) := by
      intro x; rw [ev_comb, ev_mulL]; ring
    simp only [e3]
    rw [integral_const_mul, h, cst_sq pp]
    field_simp
  obtain ⟨ccA, hccA⟩ : ∃ c, c = cst N1 := ⟨_, rfl⟩
  obtain ⟨ccB, hccB⟩ : ∃ c, c = cst N2 := ⟨_, rfl⟩
  rw [← hccA, ← hccB]
  rw [← hccA] at nA oAB oBA
  rw [← hccB] at nB oAB oBA
  fin_cases k <;> fin_cases l
  · exact (nA).trans (if_pos rfl).symm
  · exact (oAB).trans (if_neg (by decide)).symm
  · exact (sp A ccA 0).trans (if_neg (by decide)).symm
  · exact (sp A ccA 1).trans (if_neg (by decide)).symm
  · exact (sp A ccA 2).trans (if_neg (by decide)).symm
  · exact (oBA).trans (if_neg (by decide)).symm
  · exact (nB).trans (if_pos rfl).symm
  · exact (sp B ccB 0).trans (if_neg (by decide)).symm
  · exact (sp B ccB 1).trans (if_neg (by decide)).symm
  · exact (sp B ccB 2).trans (if_neg (by decide)).symm
  · exact (ps A ccA 0).trans (if_neg (by decide)).symm
  · exact (ps B ccB 0).trans (if_neg (by decide)).symm
  · exact (nP 0).trans (if_pos rfl).symm
  · exact (pq 0 1 (by decide)).trans (if_neg (by decide)).symm
  · exact (pq 0 2 (by decide)).trans (if_neg (by decide)).symm
  · exact (ps A ccA 1).trans (if_neg (by decide)).symm
  · exact (ps B ccB 1).trans (if_neg (by decide)).symm
  · exact (pq 1 0 (by decide)).trans (if_neg (by decide)).symm
  · exact (nP 1).trans (if_pos rfl).symm
  · exact (pq 1 2 (by decide)).trans (if_neg (by decide)).symm
  · exact (ps A ccA 2).trans (if_neg (by decide)).symm
  · exact (ps B ccB 2).trans (if_neg (by decide)).symm
  · exact (pq 2 0 (by decide)).trans (if_neg (by decide)).symm
  · exact (pq 2 1 (by decide)).trans (if_neg (by decide)).symm
  · exact (nP 2).trans (if_pos rfl).symm

/-- one-electron energy, divided by two -/
def one (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  (I1 (shL 2 (comb (mulL (derL A) (derL A)))) / 2 - 9 * I1 (shL 1 (comb (mulL A A)))) / N1 +
  (I1 (shL 2 (comb (mulL (derL B) (derL B)))) / 2 - 9 * I1 (shL 1 (comb (mulL B B)))) / N2 +
  ((3 * I1 (shL 2 (comb (mulL P P))) + 2 * I1 (shL 2 (shL 1 (mulL P (derL P)))) +
    I1 (shL 2 (shL 2 (mulL (derL P) (derL P))))) / 2 - 9 * I1 (shL 2 (shL 1 (comb (mulL P P))))) / Np

lemma one_energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np) :
    ∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) = (one A B P N1 N2 Np : ℝ) := by
  have dA := rad _ (pos_comb (pos_mulL (pos_derL hA) (pos_derL hA)))
  have dB := rad _ (pos_comb (pos_mulL (pos_derL hB) (pos_derL hB)))
  have vA := rad_inv _ (pos_comb (pos_mulL hA hA))
  have vB := rad_inv _ (pos_comb (pos_mulL hB hB))
  have t1 := rad _ (pos_comb (pos_mulL hP hP))
  have t2 := rad _ (pos_shL 1 (pos_mulL hP (pos_derL hP)))
  have t3 := rad _ (pos_shL 2 (pos_mulL (pos_derL hP) (pos_derL hP)))
  have t4 := rad _ (pos_shL 1 (pos_comb (pos_mulL hP hP)))
  have tot := ((Ra.smul (cst N1 ^ 2 / 2) dA).add (Ra.smul (-9 * cst N1 ^ 2) vA)).add
    (((Ra.smul (cst N2 ^ 2 / 2) dB).add (Ra.smul (-9 * cst N2 ^ 2) vB)).add
    (((Ra.smul (3 * cst Np ^ 2 / 2) t1).add (Ra.smul (cst Np ^ 2) t2)).add
    ((Ra.smul (cst Np ^ 2 / 2) t3).add (Ra.smul (-9 * cst Np ^ 2) t4))))
  have e := tot.2
  have hv : ∀ v w : ℝ, v = w → (∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2)) = v →
      (∫ x, ∑ k, ((∑ α, gorb A B P (cst N1) (cst N2) (cst Np) k α x ^ 2) / 2 -
      9 / ‖x‖ * orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2)) = w := fun v w h h' => h'.trans h
  refine hv _ _ ?_ (Eq.trans (integral_congr_ae ?_) e)
  · have q1 : (0 : ℝ) < N1 := by exact_mod_cast p1
    have q2 : (0 : ℝ) < N2 := by exact_mod_cast p2
    have qp : (0 : ℝ) < Np := by exact_mod_cast pp
    rw [cst_sq p1, cst_sq p2, cst_sq pp]
    unfold one
    push_cast
    field_simp
    ring
  · filter_upwards [ae_ne] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hs := sq_sum x
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, orb, gorb, gs, gp, Matrix.cons_val, ev_comb, ev_mulL, ev_shL]
    simp only [Fin.isValue, reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
    generalize ev A ‖x‖ = a
    generalize ev B ‖x‖ = b
    generalize ev P ‖x‖ = p
    generalize ev (derL A) ‖x‖ = a'
    generalize ev (derL B) ‖x‖ = b'
    generalize ev (derL P) ‖x‖ = p'
    generalize x 0 = x0 at *
    generalize x 1 = x1 at *
    generalize x 2 = x2 at *
    generalize ‖x‖ = r at *
    generalize cst N1 = c1
    generalize cst N2 = c2
    generalize cst Np = c3
    field_simp
    have h2 : x2 ^ 2 = r ^ 2 - x0 ^ 2 - x1 ^ 2 := by linarith
    have h4 : x2 ^ 4 = (r ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [← h2]; ring
    ring_nf
    simp only [h2, h4]
    ring

lemma one_int {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) (cA cB cP : ℝ) (k : Fin 5) :
    Integrable fun x => (∑ α, gorb A B P cA cB cP k α x ^ 2) / 2 - 9 / ‖x‖ * orb A B P cA cB cP k x ^ 2 := by
  refine Integrable.sub (Integrable.div_const (integrable_finsetSum _ fun α _ => ?_) _) ?_
  · have h := (orb_h1 hA hB hP zA zB zP cA cB cP k).2.1 α
    have h2 := (memLp_two_iff_integrable_sq_norm h.1).1 h
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2
  · have ss : ∀ (A : List T1) (_ : PosL A) (c : ℝ), Integrable fun x : E3 => 9 / ‖x‖ * (c * ev A ‖x‖) ^ 2 := by
      intro A hA c
      refine ((rad_inv _ (pos_mulL hA hA)).1.const_mul (9 * c ^ 2)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [ev_mulL]; ring
    have pq : ∀ (m : Fin 3), Integrable fun x : E3 => 9 / ‖x‖ * (cP * (x m * ev P ‖x‖)) ^ 2 := by
      intro m
      have hc : Measurable fun x : E3 => ev P ‖x‖ := ((ev_cont P).comp continuous_norm).measurable
      refine ((rad _ (pos_shL 1 (pos_mulL hP hP))).1.const_mul (9 * cP ^ 2)).mono (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ev_shL, ev_mulL, abs_of_nonneg (by positivity),
        abs_of_nonneg (by have := norm_nonneg x; have := mul_self_nonneg (ev P ‖x‖); positivity)]
      by_cases hx : x = 0
      · subst hx; simp
      · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
        have h1 : x m ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (comp_le x m) 2
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        have h2 : 0 ≤ 9 * (cP * ev P ‖x‖) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    fin_cases k
    · exact ss A hA cA
    · exact ss B hB cB
    · exact pq 0
    · exact pq 1
    · exact pq 2

/-! ### The two-electron part -/

def rho (A B P : List T1) (N1 N2 Np : ℚ) : List T1 :=
  comb (scL (1 / N1) (comb (mulL A A)) ++ scL (1 / N2) (comb (mulL B B)) ++ scL (1 / Np) (shL 2 (comb (mulL P P))))
def KK (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  V (comb (mulL A A)) (comb (mulL A A)) 0 / (N1 * N1) + V (comb (mulL B B)) (comb (mulL B B)) 0 / (N2 * N2) +
  2 * V (mulL A B) (mulL A B) 0 / (N1 * N2) +
  (2 * V (shL 2 (mulL A P)) (mulL A P) 0 - V (mulL A P) (mulL A P) 1) / (N1 * Np) +
  (2 * V (shL 2 (mulL B P)) (mulL B P) 0 - V (mulL B P) (mulL B P) 1) / (N2 * Np) +
  (2 * V (shL 4 (comb (mulL P P))) (comb (mulL P P)) 0 + 2 * V (shL 2 (comb (mulL P P))) (shL 2 (comb (mulL P P))) 0 -
    4 * V (shL 2 (comb (mulL P P))) (comb (mulL P P)) 1 + V (comb (mulL P P)) (comb (mulL P P)) 2) / (4 * (Np * Np))
def Etot (A B P : List T1) (N1 N2 Np : ℚ) : ℚ :=
  2 * one A B P N1 N2 Np + V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2

lemma inner_eq (x y : E3) : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := by
  have h : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  rw [h, ← sq_sum x, ← sq_sum y]; ring

lemma two_energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) {N1 N2 Np : ℚ}
    (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np) :
    ∫ x, ∫ y, (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k y ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y) ^ 2) / dist x y =
      ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2 : ℚ) : ℝ) := by
  have hAA := pos_comb (pos_mulL hA hA)
  have hBB := pos_comb (pos_mulL hB hB)
  have hPP := pos_comb (pos_mulL hP hP)
  have hAB := pos_mulL hA hB
  have hAP := pos_mulL hA hP
  have hBP := pos_mulL hB hP
  have hR : PosL (rho A B P N1 N2 Np) :=
    pos_comb (pos_append (pos_append (pos_scL _ hAA) (pos_scL _ hBB)) (pos_scL _ (pos_shL 2 hPP)))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (4 * π) := ⟨_, rfl⟩
  have k2 : κ ^ 2 * (8 * π ^ 2) = 1 / 2 := by rw [hκ]; field_simp; norm_num
  have w0 := (pair_V _ _ hR hR 0 (by norm_num)).smul (2 * κ ^ 2)
  have w1 := (pair_V _ _ hAA hAA 0 (by norm_num)).smul (-(κ ^ 2 * ((N1 : ℝ)⁻¹ * (N1 : ℝ)⁻¹)))
  have w2 := (pair_V _ _ hBB hBB 0 (by norm_num)).smul (-(κ ^ 2 * ((N2 : ℝ)⁻¹ * (N2 : ℝ)⁻¹)))
  have w3 := (pair_V _ _ hAB hAB 0 (by norm_num)).smul (-(2 * κ ^ 2 * ((N1 : ℝ)⁻¹ * (N2 : ℝ)⁻¹)))
  have x1 := pair_V _ _ (pos_shL 2 hAP) hAP 0 (by norm_num)
  have w4 := ((x1.add x1.swap).add ((pair_V _ _ hAP hAP 1 (by norm_num)).smul (-1))).smul (-(κ ^ 2 * ((N1 : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have x2 := pair_V _ _ (pos_shL 2 hBP) hBP 0 (by norm_num)
  have w5 := ((x2.add x2.swap).add ((pair_V _ _ hBP hBP 1 (by norm_num)).smul (-1))).smul (-(κ ^ 2 * ((N2 : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have x3 := pair_V _ _ (pos_shL 4 hPP) hPP 0 (by norm_num)
  have x4 := pair_V _ _ (pos_shL 2 hPP) (pos_shL 2 hPP) 0 (by norm_num)
  have x5 := pair_V _ _ (pos_shL 2 hPP) hPP 1 (by norm_num)
  have x6 := pair_V _ _ hPP hPP 2 (by norm_num)
  have w6 := (((x3.add x3.swap).add (x4.smul 2)).add (((x5.add x5.swap).smul (-2)).add x6)).smul
    (-(κ ^ 2 / 4 * ((Np : ℝ)⁻¹ * (Np : ℝ)⁻¹)))
  have tot := (((w0.add w1).add (w2.add w3)).add ((w4.add w5).add w6))
  have hRx : ∀ x : E3, ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2 = κ * ((N1 : ℝ)⁻¹ * ev A ‖x‖ ^ 2 +
      (N2 : ℝ)⁻¹ * ev B ‖x‖ ^ 2 + (Np : ℝ)⁻¹ * (‖x‖ ^ 2 * ev P ‖x‖ ^ 2)) := by
    intro x
    simp only [Fin.sum_univ_five, orb, Matrix.cons_val]
    have c1 := cst_sq p1
    have c2 := cst_sq p2
    have c3 := cst_sq pp
    rw [← hκ] at c1 c2 c3
    rw [← sq_sum x]
    linear_combination (ev A ‖x‖ ^ 2) * c1 + (ev B ‖x‖ ^ 2) * c2 + ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * ev P ‖x‖ ^ 2) * c3
  have hPx : ∀ x y : E3, ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y =
      κ * ((N1 : ℝ)⁻¹ * (ev A ‖x‖ * ev A ‖y‖) + (N2 : ℝ)⁻¹ * (ev B ‖x‖ * ev B ‖y‖) +
        (Np : ℝ)⁻¹ * ((‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 * (ev P ‖x‖ * ev P ‖y‖))) := by
    intro x y
    simp only [Fin.sum_univ_five, orb, Matrix.cons_val]
    have c1 := cst_sq p1
    have c2 := cst_sq p2
    have c3 := cst_sq pp
    rw [← hκ] at c1 c2 c3
    rw [← inner_eq x y]
    linear_combination (ev A ‖x‖ * ev A ‖y‖) * c1 + (ev B ‖x‖ * ev B ‖y‖) * c2 +
      ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (ev P ‖x‖ * ev P ‖y‖)) * c3
  have fin : Pair (fun z : E3 × E3 => (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.1 ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.2 ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k z.1 * orb A B P (cst N1) (cst N2) (cst Np) k z.2) ^ 2) / dist z.1 z.2)
      ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 - KK A B P N1 N2 Np / 2 : ℚ) : ℝ) := by
    refine tot.congr (fun z => ?_) ?_
    · have hd : dist z.2 z.1 = dist z.1 z.2 := dist_comm _ _
      simp only [hRx, hPx, rho, ev_comb, ev_append, ev_scL, ev_mulL, ev_shL, hd]
      push_cast
      generalize ev A ‖z.1‖ = a
      generalize ev B ‖z.1‖ = b
      generalize ev P ‖z.1‖ = p
      generalize ev A ‖z.2‖ = a'
      generalize ev B ‖z.2‖ = b'
      generalize ev P ‖z.2‖ = p'
      generalize ‖z.1‖ = r
      generalize ‖z.2‖ = s
      generalize dist z.1 z.2 = w
      ring
    · unfold KK
      push_cast
      have k3 : κ ^ 2 * π ^ 2 = 1 / 16 := by linarith
      generalize ((V (rho A B P N1 N2 Np) (rho A B P N1 N2 Np) 0 : ℚ) : ℝ) = v0
      generalize ((V (comb (mulL A A)) (comb (mulL A A)) 0 : ℚ) : ℝ) = v1
      generalize ((V (comb (mulL B B)) (comb (mulL B B)) 0 : ℚ) : ℝ) = v2
      generalize ((V (mulL A B) (mulL A B) 0 : ℚ) : ℝ) = v3
      generalize ((V (shL 2 (mulL A P)) (mulL A P) 0 : ℚ) : ℝ) = v4
      generalize ((V (mulL A P) (mulL A P) 1 : ℚ) : ℝ) = v5
      generalize ((V (shL 2 (mulL B P)) (mulL B P) 0 : ℚ) : ℝ) = v6
      generalize ((V (mulL B P) (mulL B P) 1 : ℚ) : ℝ) = v7
      generalize ((V (shL 4 (comb (mulL P P))) (comb (mulL P P)) 0 : ℚ) : ℝ) = v8
      generalize ((V (shL 2 (comb (mulL P P))) (shL 2 (comb (mulL P P))) 0 : ℚ) : ℝ) = v9
      generalize ((V (shL 2 (comb (mulL P P))) (comb (mulL P P)) 1 : ℚ) : ℝ) = v10
      generalize ((V (comb (mulL P P)) (comb (mulL P P)) 2 : ℚ) : ℝ) = v11
      simp only [div_eq_mul_inv, mul_inv]
      generalize (N1 : ℝ)⁻¹ = n1
      generalize (N2 : ℝ)⁻¹ = n2
      generalize (Np : ℝ)⁻¹ = n3
      have e : ∀ X : ℝ, X = 16 * (κ ^ 2 * π ^ 2) * X := fun X => by rw [k3]; ring
      rw [e (v0 - _)]
      ring
  rw [← fin.2]
  exact integral_integral (f := fun x y => (2 * ((∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x ^ 2) *
        ∑ k, orb A B P (cst N1) (cst N2) (cst Np) k y ^ 2) -
      (∑ k, orb A B P (cst N1) (cst N2) (cst Np) k x * orb A B P (cst N1) (cst N2) (cst Np) k y) ^ 2) / dist x y) fin.1

/-- energy of the closed shell built from three exponential lists -/
theorem energy {A B P : List T1} (hA : PosL A) (hB : PosL B) (hP : PosL P) (zA : Pow0 A) (zB : Pow0 B)
    (zP : Pow0 P) {N1 N2 Np : ℚ} (p1 : 0 < N1) (p2 : 0 < N2) (pp : 0 < Np)
    (e1 : N1 = I1 (shL 2 (comb (mulL A A)))) (e2 : N2 = I1 (shL 2 (comb (mulL B B))))
    (ep : Np = I1 (shL 4 (comb (mulL P P))) / 3) (e12 : I1 (shL 2 (mulL A B)) = 0) :
    ∃ (φ : Fin 10 → E3 → Fin 2 → ℂ) (g : Fin 10 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      hfEnergy 9 φ g = (Etot A B P N1 N2 Np : ℝ) := by
  obtain ⟨φ, g, h1, h2⟩ := closed_shell (orb A B P (cst N1) (cst N2) (cst Np)) (gorb A B P (cst N1) (cst N2) (cst Np))
    (orb_h1 hA hB hP zA zB zP _ _ _) (orth hA hB hP p1 p2 pp e1 e2 ep e12) 9
    (one_int hA hB hP zA zB zP _ _ _)
  refine ⟨φ, g, h1, ?_⟩
  rw [h2, one_energy hA hB hP p1 p2 pp, two_energy hA hB hP p1 p2 pp]
  unfold Etot
  push_cast
  ring
end HF
#print axioms HF.energy
