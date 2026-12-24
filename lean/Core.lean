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

lemma M_symm (x : ℝ) (S : Finset V) : (M G x S)ᵀ = M G x S := by
  ext i j
  rw [transpose_apply, M_apply, M_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [h, h', if_false]
    congr 1
    rw [G.adj_comm]
    exact propext ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

lemma adj_symm (x : ℝ) (S : Finset V) (i j : V) :
    (M G x S).adjugate i j = (M G x S).adjugate j i := by
  conv_lhs => rw [← M_symm, ← adjugate_transpose, transpose_apply]

lemma adj_diag (x : ℝ) (S : Finset V) (v : V) : (M G x S).adjugate v v = D G x (S.erase v) := by
  rw [adjugate_apply, det_row_unit]

/-- Determinant of a matrix with no entries from outside `S` into `S`. -/
lemma det_blocks (A B C : Matrix V V ℂ) (S : Finset V)
    (hA : ∀ i ∉ S, ∀ j ∈ S, A i j = 0)
    (hB : ∀ i ∈ S, ∀ j ∈ S, B i j = A i j)
    (hB' : ∀ i ∉ S, ∀ j, B i j = if i = j then 1 else 0)
    (hC : ∀ i ∉ S, ∀ j ∉ S, C i j = A i j)
    (hC' : ∀ i ∈ S, ∀ j, C i j = if i = j then 1 else 0) : A.det = B.det * C.det := by
  rw [twoBlockTriangular_det A (fun i => i ∈ S) hA,
    twoBlockTriangular_det B (fun i => i ∈ S) (fun i hi j hj => by
      rw [hB' i hi, if_neg]; rintro rfl; exact hi hj),
    twoBlockTriangular_det' C (fun i => i ∈ S) (fun i hi j hj => by
      rw [hC' i hi, if_neg]; rintro rfl; exact hj hi)]
  have e1 : B.toSquareBlockProp (fun i => i ∈ S) = A.toSquareBlockProp (fun i => i ∈ S) := by
    ext i j; exact hB i i.2 j j.2
  have e2 : B.toSquareBlockProp (fun i => ¬ i ∈ S) = 1 := by
    ext i j
    rw [toSquareBlockProp_def, of_apply, hB' i i.2, one_apply]
    simp only [Subtype.ext_iff]
  have e3 : C.toSquareBlockProp (fun i => ¬ i ∈ S) = A.toSquareBlockProp (fun i => ¬ i ∈ S) := by
    ext i j; exact hC i i.2 j j.2
  have e4 : C.toSquareBlockProp (fun i => i ∈ S) = 1 := by
    ext i j
    rw [toSquareBlockProp_def, of_apply, hC' i i.2, one_apply]
    simp only [Subtype.ext_iff]
  rw [e1, e2, e3, e4, det_one, det_one, mul_one, one_mul]

omit [Fintype V] in
lemma M_out (x : ℝ) (S : Finset V) (i j : V) (hi : i ∉ S) :
    M G x S i j = if i = j then 1 else 0 := by
  rw [M_apply]
  by_cases h : i = j
  · simp [h, h ▸ hi]
  · simp [h, hi]

lemma D_union (x : ℝ) (S T : Finset V) (hd : Disjoint S T) (h : ∀ i ∈ S, ∀ j ∈ T, ¬ G.Adj i j) :
    D G x (S ∪ T) = D G x S * D G x T := by
  have hTS : ∀ j ∈ T, j ∉ S := fun j hj hj' => Finset.disjoint_left.1 hd hj' hj
  refine det_blocks _ _ _ S ?_ ?_ (fun i hi j => M_out G x S i j hi) ?_
    (fun i hi j => M_out G x T i j (fun h' => hTS i h' hi))
  · intro i hi j hj
    have hij : ¬ i = j := by rintro rfl; exact hi hj
    rw [M_apply, if_neg hij, if_neg]
    rintro ⟨a, _, c⟩
    rcases Finset.mem_union.1 a with a | a
    · exact hi a
    · exact h j hj i a c.symm
  · intro i hi j hj
    simp [M_apply, hi, hj]
  · intro i hi j hj
    simp [M_apply, hi, hj]

/-- Cut-vertex formula. -/
lemma D_cut (x : ℝ) (S T : Finset V) (u : V) (hS : u ∉ S) (hT : u ∉ T) (hd : Disjoint S T)
    (h : ∀ i ∈ S, ∀ j ∈ T, ¬ G.Adj i j) :
    D G x (insert u (S ∪ T)) = D G x (insert u S) * D G x T + D G x S * D G x (insert u T)
      - x * (D G x S * D G x T) := by
  have hTS : ∀ j ∈ T, j ∉ S := fun j hj hj' => Finset.disjoint_left.1 hd hj' hj
  have hUT : ∀ j ∈ T, ¬ j = u := by rintro j hj rfl; exact hT hj
  have hUS : ∀ j ∈ S, ¬ j = u := by rintro j hj rfl; exact hS hj
  have hu : u ∉ S ∪ T := by simp [hS, hT]
  -- one side of the row expansion
  have side : ∀ S T : Finset V, u ∉ S → u ∉ T → (∀ j ∈ T, j ∉ S) →
      (∀ i ∈ S, ∀ j ∈ T, ¬ G.Adj i j) →
      ((M G x (insert u (S ∪ T))).updateRow u (M G x (insert u S) u)).det
        = D G x T * D G x (insert u S) := by
    intro S T hS hT hTS h
    have hUT : ∀ j ∈ T, ¬ j = u := by rintro j hj rfl; exact hT hj
    refine det_blocks _ _ _ T ?_ ?_ (fun i hi j => M_out G x T i j hi) ?_
      (fun i hi j => M_out G x (insert u S) i j (by simp [hUT i hi, hTS i hi]))
    · intro i hi j hj
      have hij : ¬ i = j := by rintro rfl; exact hi hj
      by_cases hiu : i = u
      · subst hiu
        rw [updateRow_self, M_apply, if_neg hij, if_neg]
        rintro ⟨_, b, _⟩
        exact (by simp [hUT j hj, hTS j hj] : j ∉ insert i S) b
      · rw [updateRow_ne hiu, M_apply, if_neg hij, if_neg]
        rintro ⟨a, _, c⟩
        rcases Finset.mem_union.1 ((Finset.mem_insert.1 a).resolve_left hiu) with a | a
        · exact h i a j hj c
        · exact hi a
    · intro i hi j hj
      rw [updateRow_ne (hUT i hi)]
      simp [M_apply, hi, hj]
    · intro i hi j hj
      by_cases hiu : i = u
      · subst hiu; rw [updateRow_self]
      · rw [updateRow_ne hiu]
        simp [M_apply, hi, hj]
  have hrow : M G x (insert u (S ∪ T)) u
      = (M G x (insert u S) u + M G x (insert u T) u) + (-(x : ℂ)) • (Pi.single u 1 : V → ℂ) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = u
    · subst hj
      simp [M_apply]
    · have hj' : ¬ u = j := fun e => hj e.symm
      rw [Pi.single_eq_of_ne hj]
      by_cases h1 : j ∈ S
      · have h2 : j ∉ T := fun h' => hTS j h' h1
        simp [M_apply, hj, hj', h1, h2]
      · simp [M_apply, hj, hj', h1]
  have e0 : D G x (insert u (S ∪ T)) = ((M G x (insert u (S ∪ T))).updateRow u
      ((M G x (insert u S) u + M G x (insert u T) u) + (-(x : ℂ)) • (Pi.single u 1 : V → ℂ))).det := by
    rw [← hrow, updateRow_eq_self]; rfl
  have e2 := side T S hT hS (fun j hj hj' => hTS j hj' hj) (fun i hi j hj hadj => h j hj i hi hadj.symm)
  rw [Finset.union_comm T S] at e2
  rw [e0, det_updateRow_add, det_updateRow_add, det_updateRow_smul, side S T hS hT hTS h, e2,
    det_row_unit, Finset.erase_insert hu, D_union G x S T hd h]
  ring

/-- Two unit rows, swapped. -/
lemma det_swap_aux (x : ℝ) (F : Finset V) (u i j : V) (hu : u ∉ F) (hi : i ≠ u) (hj : j ≠ u) :
    (((M G x (insert u F)).updateRow u (Pi.single j 1)).updateRow i (Pi.single u 1)).det
      = - (M G x F).adjugate j i := by
  have hi' : u ≠ i := hi.symm
  have h1 : (((M G x (insert u F)).updateRow u (Pi.single j 1)).updateRow i (Pi.single u 1)).submatrix
      (Equiv.swap u i) id
      = ((M G x (insert u F)).updateRow u (Pi.single u 1)).updateRow i (Pi.single j 1) := by
    ext a b
    rw [submatrix_apply, id]
    by_cases ha : a = u
    · subst ha
      rw [Equiv.swap_apply_left, updateRow_self, updateRow_ne hi', updateRow_self]
    · by_cases ha' : a = i
      · subst ha'
        rw [Equiv.swap_apply_right, updateRow_ne hi', updateRow_self, updateRow_self]
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha', updateRow_ne ha', updateRow_ne ha,
          updateRow_ne ha', updateRow_ne ha]
  have h2 := det_permute (Equiv.swap u i)
    (((M G x (insert u F)).updateRow u (Pi.single j 1)).updateRow i (Pi.single u 1))
  rw [h1, Equiv.Perm.sign_swap hi'] at h2
  have h3 : (((M G x (insert u F)).updateRow u (Pi.single u 1)).updateRow i (Pi.single j 1)).det
      = (M G x F).adjugate j i := by
    rw [adjugate_apply, det_clean _ u (by rw [updateRow_ne hi', updateRow_self])]
    congr 1
    ext a b
    by_cases hb : b = u
    · subst hb
      rw [updateCol_self]
      by_cases ha : a = i
      · subst ha
        rw [updateRow_self, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj.symm]
      · rw [updateRow_ne ha]
        by_cases hab : a = b
        · subst hab; simp [M_apply, hu]
        · simp [M_apply, hab, hu]
    · rw [updateCol_ne hb]
      by_cases ha : a = i
      · subst ha; rw [updateRow_self, updateRow_self]
      · rw [updateRow_ne ha, updateRow_ne ha]
        by_cases hau : a = u
        · subst hau
          have : ¬ a = b := fun e => hb e.symm
          rw [updateRow_self, Pi.single_eq_of_ne hb]
          simp [M_apply, this, hu]
        · rw [updateRow_ne hau]
          simp [M_apply, hau, hb]
  rw [h3] at h2
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2
  rw [h2, neg_neg]

/-- Expansion at a vertex. -/
lemma D_vertex (x : ℝ) (F : Finset V) (u : V) (hu : u ∉ F) :
    D G x (insert u F) = x * D G x F
      + ∑ j ∈ F.filter (G.Adj u), ∑ i ∈ F.filter (G.Adj u), (M G x F).adjugate j i := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hne : ∀ i ∈ F, i ≠ u := by rintro i hi rfl; exact hu hi
  have key : ∀ j ∈ F, G.Adj u j → (M G x (insert u F)).adjugate j u
      = - Complex.I * ∑ i ∈ F.filter (G.Adj u), (M G x F).adjugate j i := by
    intro j hj hadj
    rw [adjugate_apply, det_eq_sum_mul_adjugate_col _ u, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (F.filter (G.Adj u)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hiF, hui⟩ := Finset.mem_filter.1 hi
      have hiu := hne i hiF
      rw [updateRow_ne hiu, adjugate_apply, det_swap_aux G x F u i j hu hiu (hne j hj)]
      have : M G x (insert u F) i u = Complex.I := by simp [M_apply, hiu, hiF, hui.symm]
      rw [this]; ring
    · intro i _ hi
      by_cases hiu : i = u
      · subst hiu
        rw [updateRow_self, Pi.single_eq_of_ne (hne j hj).symm, zero_mul]
      · have : M G x (insert u F) i u = 0 := by
          rw [M_apply, if_neg hiu, if_neg]
          rintro ⟨a, _, c⟩
          exact hi (Finset.mem_filter.2 ⟨(Finset.mem_insert.1 a).resolve_left hiu, c.symm⟩)
        rw [updateRow_ne hiu, this, zero_mul]
  rw [D, det_eq_sum_mul_adjugate_row _ u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  congr 1
  · rw [adj_diag, Finset.erase_insert hu]
    simp [M_apply]
  · rw [← Finset.sum_subset (s₁ := F.filter (G.Adj u))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hjF, huj⟩ := Finset.mem_filter.1 hj
      have hju := (hne j hjF).symm
      rw [key j hjF huj]
      have : M G x (insert u F) u j = Complex.I := by simp [M_apply, hju, hjF, huj]
      rw [this]
      linear_combination (-(∑ i ∈ F.filter (G.Adj u), (M G x F).adjugate j i)) * hI
    · intro j hj
      exact Finset.mem_erase.2 ⟨hne j (Finset.mem_filter.1 hj).1, Finset.mem_univ j⟩
    · intro j hj hj'
      have hju : ¬ u = j := fun e => (Finset.mem_erase.1 hj).1 e.symm
      have : M G x (insert u F) u j = 0 := by
        rw [M_apply, if_neg hju, if_neg]
        rintro ⟨_, b, c⟩
        exact hj' (Finset.mem_filter.2 ⟨(Finset.mem_insert.1 b).resolve_left (fun e => hju e.symm), c⟩)
      rw [this, zero_mul]

/-- Cofactor recursion along a pendant vertex. -/
lemma adj_pendant (x : ℝ) (F : Finset V) (a b w : V) (ha : a ∉ F) (hb : b ∈ F) (hab : G.Adj a b)
    (h : ∀ v ∈ F, G.Adj a v → v = b) (hw : w ≠ a) :
    (M G x (insert a F)).adjugate a w = - Complex.I * (M G x F).adjugate b w := by
  have hba : b ≠ a := by rintro rfl; exact ha hb
  have hab' : ¬ a = b := fun e => hba e.symm
  rw [adjugate_apply, det_eq_sum_mul_adjugate_row _ a, Finset.sum_eq_single b]
  · rw [updateRow_ne hw.symm, adjugate_apply, updateRow_comm _ hw.symm.symm,
      det_swap_aux G x F a w b ha hw hba]
    have : M G x (insert a F) a b = Complex.I := by simp [M_apply, hab', hb, hab]
    rw [this]; ring
  · intro j _ hj
    rw [updateRow_ne hw.symm]
    by_cases hja : j = a
    · subst hja
      have : ((M G x (insert j F)).updateRow w (Pi.single j 1)).adjugate j j = 0 := by
        rw [adjugate_apply]
        refine det_zero_of_row_eq hw ?_
        rw [updateRow_ne hw, updateRow_self, updateRow_self]
      rw [this, mul_zero]
    · have hja' : ¬ a = j := fun e => hja e.symm
      have : M G x (insert a F) a j = 0 := by
        rw [M_apply, if_neg hja', if_neg]
        rintro ⟨_, c, d⟩
        exact hj (h j ((Finset.mem_insert.1 c).resolve_left hja) d)
      rw [this, zero_mul]
  · intro hb'; exact absurd (Finset.mem_univ b) hb'

end Bicyclic
