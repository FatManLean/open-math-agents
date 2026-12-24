import Mathlib

/-! Pendant-vertex recursion and the forest bound for `det (x + i A)` on vertex subsets. -/

namespace Bicyclic

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `x + i A` on the vertices of `S`, identity elsewhere. -/
noncomputable def M (x : ℝ) (S : Finset V) : Matrix V V ℂ := Matrix.of fun i j =>
  if i = j then (if i ∈ S then (x : ℂ) else 1)
  else if i ∈ S ∧ j ∈ S ∧ G.Adj i j then Complex.I else 0

noncomputable def D (x : ℝ) (S : Finset V) : ℂ := (M G x S).det

omit [Fintype V] in
lemma M_apply (x : ℝ) (S : Finset V) (i j : V) : M G x S i j =
    if i = j then (if i ∈ S then (x : ℂ) else 1)
    else if i ∈ S ∧ j ∈ S ∧ G.Adj i j then Complex.I else 0 := rfl

lemma D_empty (x : ℝ) : D G x ∅ = 1 := by
  have : M G x ∅ = 1 := by
    ext i j
    by_cases h : i = j <;> simp [M_apply, h, Matrix.one_apply]
  rw [D, this, det_one]

lemma det_updateRow_eq_col (A : Matrix V V ℂ) (u : V) :
    (A.updateRow u (Pi.single u 1)).det = (A.updateCol u (Pi.single u 1)).det := by
  rw [← adjugate_apply, ← det_transpose (A.updateCol u _), ← updateRow_transpose,
    ← adjugate_apply, ← adjugate_transpose, transpose_apply]

/-- If row `u` is already the unit vector, column `u` may be replaced by the unit vector. -/
lemma det_clean (A : Matrix V V ℂ) (u : V) (h : A u = Pi.single u 1) :
    A.det = (A.updateCol u (Pi.single u 1)).det := by
  rw [← det_updateRow_eq_col, ← h, updateRow_eq_self]

lemma det_clean' (A : Matrix V V ℂ) (u : V) (h : ∀ i, A i u = (Pi.single u 1 : V → ℂ) i) :
    A.det = (A.updateRow u (Pi.single u 1)).det := by
  rw [det_updateRow_eq_col]
  congr 1
  ext i j
  by_cases hj : j = u
  · subst hj
    simp [h]
  · simp [hj]

lemma det_row_unit (x : ℝ) (S : Finset V) (v : V) :
    ((M G x S).updateRow v (Pi.single v 1)).det = D G x (S.erase v) := by
  rw [det_clean _ v (by simp), D]
  congr 1
  ext i j
  by_cases hi : i = v <;> by_cases hj : j = v
  · subst hi; subst hj; simp [M_apply]
  · subst hi
    have : ¬ i = j := fun h => hj h.symm
    simp [M_apply, hj, this]
  · subst hj
    simp [M_apply, hi]
  · by_cases hij : i = j
    · subst hij
      simp [M_apply, updateRow_apply, hi]
    · simp [M_apply, updateRow_apply, hi, hj, hij]

/-- A vertex with no neighbour in `S`. -/
lemma D_isolated (x : ℝ) (S : Finset V) (u : V) (hu : u ∈ S) (h : ∀ w ∈ S, ¬ G.Adj u w) :
    D G x S = x * D G x (S.erase u) := by
  have hr : M G x S = (M G x S).updateRow u ((x : ℂ) • (Pi.single u 1 : V → ℂ)) := by
    ext i j
    by_cases hi : i = u
    · subst hi
      by_cases hj : i = j
      · subst hj; simp [M_apply, hu]
      · have hj' : ¬ j = i := fun e => hj e.symm
        by_cases hjS : j ∈ S
        · simp [M_apply, hj, hj', h j hjS]
        · simp [M_apply, hj, hj', hjS]
    · simp [updateRow_apply, hi]
  rw [← det_row_unit, D, hr, det_updateRow_smul]
  simp [updateRow_idem]

/-- Pendant-vertex recursion. -/
lemma D_pendant {x : ℝ} (hx : 0 < x) (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
    (huv : G.Adj u v) (h : ∀ w ∈ S, G.Adj u w → w = v) :
    D G x S = x * D G x (S.erase u) + D G x ((S.erase u).erase v) := by
  have hne : u ≠ v := huv.ne
  have hne' : ¬ v = u := fun e => hne e.symm
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hvu : G.Adj v u := huv.symm
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  -- the matrix for `S.erase u` with `1/x` added at `(v,v)`
  obtain ⟨E, hE⟩ : ∃ E : Matrix V V ℂ, E = (M G x (S.erase u)).updateRow v
      (M G x (S.erase u) v + (x : ℂ)⁻¹ • (Pi.single v 1 : V → ℂ)) := ⟨_, rfl⟩
  have h1 : E.det = D G x (S.erase u) + (x : ℂ)⁻¹ * D G x ((S.erase u).erase v) := by
    rw [hE, det_updateRow_add, det_updateRow_smul, det_row_unit, updateRow_eq_self]
    rfl
  -- eliminate the entry `(v,u)`
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℂ, B = (M G x S).updateRow v
      (M G x S v + (-(Complex.I * (x : ℂ)⁻¹)) • M G x S u) := ⟨_, rfl⟩
  have h2 : B.det = D G x S := by
    rw [hB, det_updateRow_add_smul_self _ hne', D]
  have hcol : ∀ i, B i u = ((x : ℂ) • (Pi.single u 1 : V → ℂ)) i := by
    intro i
    rw [hB]
    by_cases hi : i = v
    · subst hi
      have e1 : M G x S i u = Complex.I := by simp [M_apply, hne', hu, hv, hvu]
      have e2 : M G x S u u = x := by simp [M_apply, hu]
      simp only [updateRow_self, Pi.add_apply, Pi.smul_apply, e1, e2, smul_eq_mul]
      rw [Pi.single_eq_of_ne hne']
      field_simp
      ring
    · rw [updateRow_ne hi]
      by_cases hiu : i = u
      · subst hiu; simp [M_apply, hu]
      · have : ¬ (i ∈ S ∧ u ∈ S ∧ G.Adj i u) := fun ⟨a, _, c⟩ => hi (h i a c.symm)
        simp [M_apply, hiu, this]
  obtain ⟨C, hC⟩ : ∃ C : Matrix V V ℂ, C = B.updateCol u (Pi.single u 1) := ⟨_, rfl⟩
  have h3 : B.det = x * C.det := by
    have : B = B.updateCol u ((x : ℂ) • (Pi.single u 1 : V → ℂ)) := by
      ext i j
      by_cases hj : j = u
      · subst hj; rw [updateCol_self, hcol]
      · rw [updateCol_ne hj]
    rw [hC]
    conv_lhs => rw [this]
    rw [det_updateCol_smul]
  have h4 : C.det = E.det := by
    rw [det_clean' C u (by intro i; rw [hC, updateCol_self])]
    congr 1
    ext i j
    rw [hC, hE, hB]
    by_cases hi : i = u
    · subst hi
      rw [updateRow_self, updateRow_ne hne]
      by_cases hj : i = j
      · subst hj; simp [M_apply]
      · have hj' : ¬ j = i := fun e => hj e.symm
        simp [M_apply, hj, hj']
    · rw [updateRow_ne hi]
      by_cases hj : j = u
      · subst hj
        rw [updateCol_self]
        by_cases hiv : i = v
        · subst hiv
          simp [M_apply, hi, hne]
        · rw [updateRow_ne hiv]
          simp [M_apply, hi]
      · rw [updateCol_ne hj]
        by_cases hiv : i = v
        · subst hiv
          rw [updateRow_self, updateRow_self]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hju : ¬ u = j := fun e => hj e.symm
          by_cases hjv : j = i
          · subst hjv
            have e2 : M G x S u j = Complex.I := by simp [M_apply, hne, hu, hv, huv]
            rw [e2]
            have : -(Complex.I * (x : ℂ)⁻¹) * Complex.I = (x : ℂ)⁻¹ := by
              linear_combination (-(x : ℂ)⁻¹) * hI
            rw [this]
            simp [M_apply, hv, hne']
          · have e2 : M G x S u j = 0 := by
              have : ¬ (u ∈ S ∧ j ∈ S ∧ G.Adj u j) := fun ⟨_, b, c⟩ => hjv (h j b c)
              simp [M_apply, hju, this]
            have hij : ¬ i = j := fun e => hjv e.symm
            rw [e2, Pi.single_eq_of_ne hjv]
            simp [M_apply, hij, hj, hi]
        · rw [updateRow_ne hiv, updateRow_ne hiv]
          simp [M_apply, hi, hj]
  rw [← h2, h3, h4, h1]
  field_simp

/-- Every vertex of `S` has two different neighbours in `S`. -/
def IsCore (S : Finset V) : Prop :=
  ∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ G.Adj u v ∧ G.Adj u w

lemma step_bound {Y x a b : ℝ} (hY : 1 < Y) (hx : x = Y - Y⁻¹) {k : ℕ} {B : ℝ}
    (ha : a ≤ B * Y ^ (k + 1)) (hb : b ≤ B * Y ^ k) : x * a + b ≤ B * Y ^ (k + 2) := by
  have hY0 : 0 < Y := by linarith
  have hx0 : 0 ≤ x := by
    rw [hx, sub_nonneg]
    exact (inv_le_one_of_one_le₀ hY.le).trans hY.le
  calc x * a + b ≤ x * (B * Y ^ (k + 1)) + B * Y ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left ha hx0) hb
    _ = B * Y ^ (k + 2) := by
        rw [hx]
        field_simp
        ring

/-- Trees never matter: a bound on all cores inside `S` gives the same bound on `S`. -/
lemma prune {Y x Z : ℝ} (hY : 1 < Y) (hx : x = Y - Y⁻¹) (hZ : 0 ≤ Z) (S : Finset V)
    (h : ∀ T ⊆ S, IsCore G T → ‖D G x T‖ ≤ Z * Y ^ T.card) : ‖D G x S‖ ≤ Z * Y ^ S.card := by
  have hY0 : 0 < Y := by linarith
  have hi1 : Y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hY
  have hx0 : 0 < x := by rw [hx]; linarith
  have hxY : x ≤ Y := by
    have : 0 < Y⁻¹ := by positivity
    linarith
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hc : IsCore G S
    · exact h S subset_rfl hc
    · obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj u w → v = w := by
        by_contra hcon
        apply hc
        intro u hu
        by_contra h2
        apply hcon
        refine ⟨u, hu, fun v hv w hw h3 h4 => ?_⟩
        by_contra h5
        exact h2 ⟨v, hv, w, hw, h5, h3, h4⟩
      have hsub : S.erase u ⊂ S := Finset.erase_ssubset hu
      have b1 := ih _ hsub (fun T hT => h T (hT.trans hsub.subset))
      have c1 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
      by_cases hv : ∃ v ∈ S, G.Adj u v
      · obtain ⟨v, hvS, huv⟩ := hv
        have hvu : v ∈ S.erase u := Finset.mem_erase.2 ⟨huv.ne', hvS⟩
        have hsub2 : (S.erase u).erase v ⊂ S := (Finset.erase_ssubset hvu).trans hsub
        have b2 := ih _ hsub2 (fun T hT => h T (hT.trans hsub2.subset))
        have c2 : ((S.erase u).erase v).card + 1 = (S.erase u).card := Finset.card_erase_add_one hvu
        rw [D_pendant G hx0 S u v hu hvS huv (fun w hw hadj => hu' w hw v hvS hadj huv)]
        have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
        calc ‖(x : ℂ) * D G x (S.erase u) + D G x ((S.erase u).erase v)‖
            ≤ x * ‖D G x (S.erase u)‖ + ‖D G x ((S.erase u).erase v)‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, hn]
          _ ≤ Z * Y ^ (((S.erase u).erase v).card + 2) := by
              refine step_bound hY hx ?_ b2
              rw [c2]; exact b1
          _ = Z * Y ^ S.card := by congr 2; omega
      · have hv' : ∀ w ∈ S, ¬ G.Adj u w := fun w hw hadj => hv ⟨w, hw, hadj⟩
        rw [D_isolated G x S u hu hv', norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le,
          ← c1, pow_succ, ← mul_assoc, mul_comm x]
        exact mul_le_mul b1 hxY hx0.le (by positivity)

/-- The characteristic polynomial at `ix` has the modulus of `det (x + iA)`. -/
lemma norm_charpoly_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x : ℝ) :
    ‖((H.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖
      = ‖D H x Finset.univ‖ := by
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  have : Matrix.scalar (Fin n) ((x : ℂ) * Complex.I) - (H.adjMatrix ℝ).map (algebraMap ℝ ℂ)
      = Complex.I • M H x Finset.univ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M_apply, mul_comm]
    · by_cases ha : H.Adj i j <;> simp [M_apply, hij, ha, Matrix.scalar_apply]
  rw [this, det_smul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  rfl

end Bicyclic
