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

omit [Fintype V] in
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
lemma det_blocks (A B C : Matrix V V ℂ) (p : V → Prop) [DecidablePred p]
    (hA : ∀ i, ¬ p i → ∀ j, p j → A i j = 0)
    (hB : ∀ i, p i → ∀ j, p j → B i j = A i j)
    (hB' : ∀ i, ¬ p i → ∀ j, B i j = if i = j then 1 else 0)
    (hC : ∀ i, ¬ p i → ∀ j, ¬ p j → C i j = A i j)
    (hC' : ∀ i, p i → ∀ j, C i j = if i = j then 1 else 0) : A.det = B.det * C.det := by
  rw [twoBlockTriangular_det A p hA,
    twoBlockTriangular_det B p (fun i hi j hj => by
      rw [hB' i hi, if_neg]; rintro rfl; exact hi hj),
    twoBlockTriangular_det' C p (fun i hi j hj => by
      rw [hC' i hi, if_neg]; rintro rfl; exact hj hi)]
  have e1 : B.toSquareBlockProp p = A.toSquareBlockProp p := by
    ext i j; exact hB i i.2 j j.2
  have e2 : B.toSquareBlockProp (fun i => ¬ p i) = 1 := by
    ext i j
    rw [toSquareBlockProp_def, of_apply, hB' i i.2, one_apply]
    simp only [Subtype.ext_iff]
  have e3 : C.toSquareBlockProp (fun i => ¬ p i) = A.toSquareBlockProp (fun i => ¬ p i) := by
    ext i j; exact hC i i.2 j j.2
  have e4 : C.toSquareBlockProp p = 1 := by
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
  refine det_blocks _ _ _ (fun i => i ∈ S) ?_ ?_ (fun i hi j => M_out G x S i j hi) ?_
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
    refine det_blocks _ _ _ (fun i => i ∈ T) ?_ ?_ (fun i hi j => M_out G x T i j hi) ?_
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

/-- `P x (k + 2)` is the determinant of a path on `k` vertices. -/
noncomputable def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (n + 2) => x * P x (n + 1) + P x n

lemma P_two (x : ℝ) : P x 2 = 1 := by simp [P]
lemma P_step (x : ℝ) (n : ℕ) : P x (n + 2) = x * P x (n + 1) + P x n := rfl

/-- `S` is `K` with a path of `k` further vertices attached at `v`; `a` is the free end. -/
inductive Tail (K : Finset V) (v : V) : Finset V → V → ℕ → Prop
  | nil : v ∈ K → Tail K v K v 0
  | cons {S : Finset V} {b : V} {k : ℕ} (a : V) : Tail K v S b k → a ∉ S → G.Adj a b →
      (∀ w ∈ S, G.Adj a w → w = b) → Tail K v (insert a S) a (k + 1)

variable {G}

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.v_mem {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) : v ∈ K := by
  induction h with
  | nil h => exact h
  | cons a _ _ _ _ ih => exact ih

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.sub {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) : K ⊆ S := by
  induction h with
  | nil h => exact subset_rfl
  | cons a _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.a_mem {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) : a ∈ S := by
  cases h with
  | nil h => exact h
  | cons a _ _ _ _ => exact Finset.mem_insert_self _ _

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.card {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) :
    S.card = K.card + k := by
  induction h with
  | nil h => rfl
  | cons a _ ha _ _ ih => rw [Finset.card_insert_of_notMem ha, ih]; ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.zero {K S : Finset V} {v a : V} (h : Tail G K v S a 0) : a = v ∧ S = K := by
  cases h with
  | nil h => exact ⟨rfl, rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.a_notMem {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) (hk : k ≠ 0) :
    a ∉ K := by
  cases h with
  | nil h => exact absurd rfl hk
  | cons a h ha _ _ => exact fun h' => ha (h.sub h')

lemma Tail.det {x : ℝ} (hx : 0 < x) {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) :
    D G x S = P x (k + 2) * D G x K + P x (k + 1) * D G x (K.erase v) ∧
    D G x (S.erase a) = P x (k + 1) * D G x K + P x k * D G x (K.erase v) := by
  induction h with
  | nil h => simp [P]
  | @cons S b k a h ha hab hu ih =>
    have e : (insert a S).erase a = S := Finset.erase_insert ha
    constructor
    · rw [D_pendant G hx (insert a S) a b (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem h.a_mem) hab ?_, e, ih.1, ih.2, P_step x (k + 1), P_step x k]
      · push_cast; ring
      · intro w hw hadj
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd hadj (G.loopless.irrefl _)
        · exact hu w hw hadj
    · rw [e, ih.1]

lemma Tail.det_erase {x : ℝ} (hx : 0 < x) {K S : Finset V} {v a : V} {k : ℕ}
    (h : Tail G K v S a k) :
    D G x (S.erase v) = P x (k + 2) * D G x (K.erase v) ∧
    (k ≠ 0 → D G x ((S.erase v).erase a) = P x (k + 1) * D G x (K.erase v)) := by
  induction h with
  | nil h => simp [P]
  | @cons S b k a h ha hab hu ih =>
    have hav : a ≠ v := by rintro rfl; exact ha (h.sub h.v_mem)
    have e : (insert a S).erase v = insert a (S.erase v) := Finset.erase_insert_of_ne hav
    have ha' : a ∉ S.erase v := fun h' => ha (Finset.mem_of_mem_erase h')
    have e' : (insert a (S.erase v)).erase a = S.erase v := Finset.erase_insert ha'
    refine ⟨?_, fun _ => by rw [e, e', ih.1]⟩
    rw [e]
    by_cases hk : k = 0
    · subst hk
      obtain ⟨rfl, rfl⟩ := h.zero
      rw [D_isolated G x _ a (Finset.mem_insert_self _ _), e']
      · simp [P]
      · intro w hw hadj
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd hadj (G.loopless.irrefl _)
        · exact (Finset.mem_erase.1 hw).1 (hu w (Finset.mem_of_mem_erase hw) hadj)
    · have hbv : b ≠ v := by rintro rfl; exact h.a_notMem hk h.v_mem
      rw [D_pendant G hx _ a b (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbv, h.a_mem⟩)) hab ?_, e', ih.1, ih.2 hk,
        P_step x (k + 1)]
      · push_cast; ring
      · intro w hw hadj
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd hadj (G.loopless.irrefl _)
        · exact hu w (Finset.mem_of_mem_erase hw) hadj

lemma Tail.adj {x : ℝ} {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) (w : V)
    (hw : w ∈ K) :
    (M G x S).adjugate a w = (-Complex.I) ^ k * (M G x K).adjugate v w := by
  induction h with
  | nil h => simp
  | @cons S b k a h ha hab hu ih =>
    rw [adj_pendant G x S a b w ha h.a_mem hab hu (by rintro rfl; exact ha (h.sub hw)), ih, pow_succ]
    ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.extend {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) (w : V) (hw : w ∉ S)
    (hn : ∀ i ∈ S, i ∉ K → ¬ G.Adj i w) : Tail G (insert w K) v (insert w S) a k := by
  induction h with
  | nil h => exact Tail.nil (Finset.mem_insert_of_mem h)
  | @cons S b k a h ha hab hu ih =>
    have hwa : w ≠ a := by rintro rfl; exact hw (Finset.mem_insert_self _ _)
    rw [Finset.insert_comm]
    refine Tail.cons a (ih (fun h' => hw (Finset.mem_insert_of_mem h'))
      (fun i hi => hn i (Finset.mem_insert_of_mem hi))) ?_ hab ?_
    · simp [hwa.symm, ha]
    · intro i hi hadj
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact absurd hadj (hn a (Finset.mem_insert_self _ _) (fun h' => ha (h.sub h')))
      · exact hu i hi hadj

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.swap {J K S : Finset V} {v a b : V} {k l : ℕ} (h : Tail G K v S a k)
    (h' : Tail G J v K b l) : ∃ K', Tail G K' v S b l ∧ Tail G J v K' a k := by
  induction h with
  | nil h => exact ⟨J, h', Tail.nil h'.v_mem⟩
  | @cons S c k a h ha hab hu ih =>
    obtain ⟨K', h1, h2⟩ := ih
    refine ⟨insert a K', h1.extend a ha ?_, Tail.cons a h2 (fun h3 => ha (h1.sub h3)) hab
      (fun w hw => hu w (h1.sub hw))⟩
    intro i hi hiK hadj
    exact hiK (hu i hi hadj.symm ▸ h2.a_mem)

lemma D_single (x : ℝ) (z : V) : D G x {z} = x := by
  rw [D_isolated G x {z} z (Finset.mem_singleton_self z)]
  · rw [Finset.erase_singleton, D_empty, mul_one]
  · intro w hw hadj
    rw [Finset.mem_singleton.1 hw] at hadj
    exact G.loopless.irrefl _ hadj

/-- Determinant of a cycle on `k + 2` vertices: vertex `u` and a path from `a` to `z`. -/
lemma cycle_det {x : ℝ} (hx : 0 < x) {S : Finset V} {u a z : V} {k : ℕ}
    (h : Tail G {z} z S a k) (hu : u ∉ S) (haz : a ≠ z)
    (hN : ∀ w ∈ S, G.Adj u w ↔ w = a ∨ w = z) :
    D G x (insert u S) = x * P x (k + 3) + 2 * P x (k + 2) + 2 * (-Complex.I) ^ k := by
  have hzS : z ∈ S := h.sub (Finset.mem_singleton_self z)
  have hk : k ≠ 0 := by rintro rfl; exact haz h.zero.1
  have hf : S.filter (G.Adj u) = {a, z} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (hN w h1).1 h2
    · rintro (rfl | rfl)
      · exact ⟨h.a_mem, (hN _ h.a_mem).2 (Or.inl rfl)⟩
      · exact ⟨hzS, (hN _ hzS).2 (Or.inr rfl)⟩
  have e1 := h.det hx
  have e2 := h.det_erase hx
  rw [D_single, Finset.erase_singleton, D_empty] at e1
  rw [Finset.erase_singleton, D_empty] at e2
  have e3 := h.adj (x := x) z (Finset.mem_singleton_self z)
  rw [adj_diag, Finset.erase_singleton, D_empty, mul_one] at e3
  rw [D_vertex G x S u hu, hf, Finset.sum_pair haz, Finset.sum_pair haz, Finset.sum_pair haz,
    adj_diag, adj_diag, adj_symm G x S z a, e3, e1.1, e1.2, e2.1, P_step x (k + 1), P_step x k]
  push_cast
  ring

/-- Three paths from `a`, `b`, `c` meeting at `v`. -/
def Spider (G : SimpleGraph V) (v : V) (F : Finset V) (a b c : V) (k l m : ℕ) : Prop :=
  ∃ K₁ K₂, Tail G K₁ v F a k ∧ Tail G K₂ v K₁ b l ∧ Tail G {v} v K₂ c m

omit [Fintype V] [DecidableRel G.Adj] in
lemma Spider.rot1 {v : V} {F : Finset V} {a b c : V} {k l m : ℕ} (h : Spider G v F a b c k l m) :
    Spider G v F b a c l k m := by
  obtain ⟨K₁, K₂, h1, h2, h3⟩ := h
  obtain ⟨K', h4, h5⟩ := h1.swap h2
  exact ⟨K', K₂, h4, h5, h3⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Spider.rot2 {v : V} {F : Finset V} {a b c : V} {k l m : ℕ} (h : Spider G v F a b c k l m) :
    Spider G v F a c b k m l := by
  obtain ⟨K₁, K₂, h1, h2, h3⟩ := h
  obtain ⟨K', h4, h5⟩ := h2.swap h3
  exact ⟨K₁, K', h1, h4, h5⟩

lemma Spider.vals {x : ℝ} (hx : 0 < x) {v : V} {F : Finset V} {a b c : V} {k l m : ℕ}
    (h : Spider G v F a b c k l m) :
    D G x F = P x (k + 2) * (P x (l + 2) * P x (m + 3) + P x (l + 1) * P x (m + 2))
        + P x (k + 1) * (P x (l + 2) * P x (m + 2)) ∧
    D G x (F.erase a) = P x (k + 1) * (P x (l + 2) * P x (m + 3) + P x (l + 1) * P x (m + 2))
        + P x k * (P x (l + 2) * P x (m + 2)) ∧
    (M G x F).adjugate a b = (-Complex.I) ^ (k + l) * P x (m + 2) := by
  obtain ⟨K₁, K₂, h1, h2, h3⟩ := h
  have e1 := h1.det hx
  have e2 := h2.det hx
  have e2' := h2.det_erase hx
  have e3 := h3.det hx
  have e3' := h3.det_erase hx
  rw [D_single, Finset.erase_singleton, D_empty] at e3
  rw [Finset.erase_singleton, D_empty] at e3'
  have e4 := h1.adj (x := x) b h2.a_mem
  rw [adj_symm G x K₁ v b, h2.adj v h2.v_mem, adj_diag, e3'.1] at e4
  have e5 : (P x (m + 3) : ℂ) = P x (m + 2) * x + P x (m + 1) * 1 := by
    rw [P_step x (m + 1)]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1.1, e2'.1, e2.1, e3.1, e3'.1, e5]; ring
  · rw [e1.2, e2'.1, e2.1, e3.1, e3'.1, e5]; ring
  · rw [e4, pow_add]; ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma Spider.card {v : V} {F : Finset V} {a b c : V} {k l m : ℕ} (h : Spider G v F a b c k l m) :
    F.card = k + l + m + 1 := by
  obtain ⟨K₁, K₂, h1, h2, h3⟩ := h
  rw [h1.card, h2.card, h3.card, Finset.card_singleton]; ring

/-- Determinant of a theta graph whose three paths have `k`, `l`, `m` inner vertices. -/
lemma theta_det {x : ℝ} (hx : 0 < x) {F : Finset V} {u v a b c : V} {k l m : ℕ}
    (h : Spider G v F a b c k l m) (hu : u ∉ F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : F.filter (G.Adj u) = {a, b, c}) :
    D G x (insert u F) =
      ((x ^ 2 * (P x (k + 2) * P x (l + 2) * P x (m + 2))
        + 2 * x * (P x (k + 1) * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x (l + 1) * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x (m + 1))
        + 2 * (P x (k + 1) * P x (l + 1) * P x (m + 2) + P x (k + 1) * P x (l + 2) * P x (m + 1)
          + P x (k + 2) * P x (l + 1) * P x (m + 1))
        + (P x k * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x l * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x m) : ℝ) : ℂ)
      + 2 * ((-Complex.I) ^ (k + l) * P x (m + 2) + (-Complex.I) ^ (k + m) * P x (l + 2)
          + (-Complex.I) ^ (l + m) * P x (k + 2)) := by
  have v1 := h.vals hx
  have v2 := h.rot1.vals hx
  have v3 := h.rot2.vals hx
  have v4 := h.rot2.rot1.vals hx
  have v5 := h.rot1.rot2.vals hx
  have hb' : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  rw [D_vertex G x F u hu, hf]
  simp only [Finset.sum_insert hb', Finset.sum_pair hbc]
  rw [adj_diag, adj_diag, adj_diag, adj_symm G x F b a, adj_symm G x F c a, adj_symm G x F c b,
    v1.2.2, v3.2.2, v5.2.2, v1.1, v1.2.1, v2.2.1, v4.2.1, P_step x (m + 1), P_step x (l + 1),
    P_step x m, P_step x l, P_step x k]
  push_cast
  ring

variable (G)

/-- Degree inside `F`. -/
def deg (F : Finset V) (w : V) : ℕ := (F.filter (G.Adj w)).card

variable {G}

omit [Fintype V] in
lemma deg_erase {F : Finset V} {a w : V} (ha : a ∈ F) (h : G.Adj w a) :
    deg G (F.erase a) w + 1 = deg G F w := by
  unfold deg
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ha, h⟩)

omit [Fintype V] in
lemma deg_erase' {F : Finset V} {a w : V} (h : ¬ G.Adj w a) :
    deg G (F.erase a) w = deg G F w := by
  unfold deg
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [h])]

omit [Fintype V] [DecidableEq V] in
lemma deg_mono {F F' : Finset V} (h : F ⊆ F') (w : V) : deg G F w ≤ deg G F' w :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype V] [DecidableEq V] in
lemma deg_le_one {F : Finset V} {a b w : V} (h : deg G F a ≤ 1) (hb : b ∈ F) (hab : G.Adj a b)
    (hw : w ∈ F) (haw : G.Adj a w) : w = b :=
  Finset.card_le_one.1 h w (Finset.mem_filter.2 ⟨hw, haw⟩) b (Finset.mem_filter.2 ⟨hb, hab⟩)

omit [Fintype V] [DecidableEq V] in
lemma deg_eq_zero {F : Finset V} {a : V} (h : ∀ b ∈ F, ¬ G.Adj a b) : deg G F a = 0 := by
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun b hb => h b hb

omit [Fintype V] in
/-- Follow the path that starts at `a`: it either reaches `v`, or it ends at some `z`. -/
lemma trace (v : V) (F : Finset V) : ∀ a ∈ F, (∀ w ∈ F, w ≠ v → deg G F w ≤ 2) →
    (a = v ∨ deg G F a ≤ 1) →
    (∃ K k, Tail G K v F a k) ∨
    (∃ z Q k, Q ⊆ F ∧ v ∉ Q ∧ Tail G {z} z Q a k ∧ (∀ i ∈ Q, ∀ j ∈ F, j ∉ Q → ¬ G.Adj i j) ∧
      deg G F z ≤ 1 ∧ (k = 0 → deg G F z = 0)) := by
  induction F using Finset.strongInduction with
  | H F ih =>
    intro a ha hdeg hav
    by_cases hv : a = v
    · subst hv
      exact Or.inl ⟨F, 0, Tail.nil ha⟩
    have ha1 : deg G F a ≤ 1 := hav.resolve_left hv
    by_cases hb : ∃ b ∈ F, G.Adj a b
    · obtain ⟨b, hbF, hab⟩ := hb
      have hbF' : b ∈ F.erase a := Finset.mem_erase.2 ⟨hab.ne', hbF⟩
      have huniq : ∀ w ∈ F, G.Adj a w → w = b := fun w hw haw => deg_le_one ha1 hbF hab hw haw
      have hF : insert a (F.erase a) = F := Finset.insert_erase ha
      have hna : a ∉ F.erase a := Finset.notMem_erase a F
      have h1 : b = v ∨ deg G (F.erase a) b ≤ 1 := by
        by_cases hbv : b = v
        · exact Or.inl hbv
        · have := deg_erase ha hab.symm
          have := hdeg b hbF hbv
          right; omega
      rcases ih _ (Finset.erase_ssubset ha) b hbF'
        (fun w hw hwv => (deg_mono (Finset.erase_subset _ _) w).trans
          (hdeg w (Finset.mem_of_mem_erase hw) hwv)) h1 with ⟨K, k, hT⟩ | ⟨z, Q, k, hQ, hvQ, hT, hno, hz, hz0⟩
      · left
        refine ⟨K, k + 1, ?_⟩
        rw [← hF]
        exact Tail.cons a hT hna hab (fun w hw => huniq w (Finset.mem_of_mem_erase hw))
      · right
        have haQ : a ∉ Q := fun h => hna (hQ h)
        have hzQ : z ∈ Q := hT.sub (Finset.mem_singleton_self z)
        refine ⟨z, insert a Q, k + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset ha (hQ.trans (Finset.erase_subset _ _))
        · simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hv h.symm, hvQ⟩
        · exact Tail.cons a hT haQ hab
            (fun w hw => huniq w (Finset.mem_of_mem_erase (hQ hw)))
        · intro i hi j hj hjQ hadj
          have hja : j ≠ a := by rintro rfl; exact hjQ (Finset.mem_insert_self _ _)
          have hjQ' : j ∉ Q := fun h => hjQ (Finset.mem_insert_of_mem h)
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hjQ' (huniq j hj hadj ▸ hT.a_mem)
          · exact hno i hi j (Finset.mem_erase.2 ⟨hja, hj⟩) hjQ' hadj
        · by_cases hk : k = 0
          · have h0 := hz0 hk
            by_cases hza : G.Adj z a
            · have := deg_erase ha hza; omega
            · have := deg_erase' (F := F) hza; omega
          · have hzb : z ≠ b := by
              rintro rfl; exact hT.a_notMem hk (Finset.mem_singleton_self z)
            have hza : ¬ G.Adj z a := fun h =>
              hzb (huniq z (Finset.mem_of_mem_erase (hQ hzQ)) h.symm)
            have := deg_erase' (F := F) hza; omega
        · intro h; omega
    · right
      have hb' : ∀ b ∈ F, ¬ G.Adj a b := fun b hb1 hb2 => hb ⟨b, hb1, hb2⟩
      have h0 := deg_eq_zero hb'
      refine ⟨a, {a}, 0, by simpa using ha, by simpa using fun h : v = a => hv h.symm,
        Tail.nil (Finset.mem_singleton_self a), ?_, by omega, fun _ => h0⟩
      intro i hi j hj _ hadj
      rw [Finset.mem_singleton.1 hi] at hadj
      exact hb' j hj hadj

/-! ### Counting edges -/

variable (G)

/-- Twice the number of edges inside `S`. -/
def W (S : Finset V) : ℕ := ∑ w ∈ S, deg G S w

/-- `C` is connected, stated through cuts. -/
def Conn (C : Finset V) : Prop :=
  ∀ A ⊆ C, A.Nonempty → A ≠ C → ∃ i ∈ A, ∃ j ∈ C, j ∉ A ∧ G.Adj i j

variable {G}

omit [Fintype V] in
lemma deg_union {S T : Finset V} (hd : Disjoint S T) (w : V) :
    deg G (S ∪ T) w = deg G S w + deg G T w := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

omit [Fintype V] in
lemma cross_symm (S T : Finset V) : ∑ i ∈ S, deg G T i = ∑ j ∈ T, deg G S j := by
  simp only [deg, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [G.adj_comm]

omit [Fintype V] in
lemma W_union {S T : Finset V} (hd : Disjoint S T) :
    W G (S ∪ T) = W G S + W G T + 2 * ∑ j ∈ T, deg G S j := by
  unfold W
  rw [Finset.sum_union hd]
  simp only [deg_union hd, Finset.sum_add_distrib]
  rw [cross_symm S T]
  ring

omit [Fintype V] in
lemma W_insert {S : Finset V} {w : V} (hw : w ∉ S) : W G (insert w S) = W G S + 2 * deg G S w := by
  have hd : Disjoint S {w} := Finset.disjoint_singleton_right.2 hw
  have h1 : insert w S = S ∪ {w} := by rw [Finset.union_comm]; rfl
  have h2 : W G {w} = 0 := by
    unfold W
    rw [Finset.sum_singleton]
    exact deg_eq_zero (fun b hb h => G.loopless.irrefl _ (Finset.mem_singleton.1 hb ▸ h))
  rw [h1, W_union hd, h2, Finset.sum_singleton]; ring

omit [Fintype V] in
lemma W_even (S : Finset V) : Even (W G S) := by
  induction S using Finset.induction_on with
  | empty => simp [W]
  | insert a S ha ih => rw [W_insert ha]; exact ih.add (even_two_mul _)

omit [Fintype V] [DecidableEq V] in
lemma deg_pos {S : Finset V} {i w : V} (hi : i ∈ S) (h : G.Adj w i) : 1 ≤ deg G S w :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩

omit [Fintype V] in
lemma W_union_ge {S T : Finset V} (hd : Disjoint S T) {i j : V} (hi : i ∈ S) (hj : j ∈ T)
    (h : G.Adj i j) : W G S + W G T + 2 ≤ W G (S ∪ T) := by
  rw [W_union hd]
  have h1 : deg G S j ≤ ∑ j ∈ T, deg G S j :=
    Finset.single_le_sum (f := fun j => deg G S j) (fun _ _ => Nat.zero_le _) hj
  have h2 := deg_pos hi h.symm
  omega

/-- Growing a set inside a connected graph never lowers the number of independent cycles. -/
lemma excess_mono (hc : Conn G Finset.univ) (S : Finset V) (hS : S.Nonempty) :
    W G S + 2 * Fintype.card V ≤ W G Finset.univ + 2 * S.card := by
  induction h : Fintype.card V - S.card generalizing S with
  | zero =>
    have h1 : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    rw [h1, Finset.card_univ]
  | succ m ih =>
    have hne : S ≠ Finset.univ := by rintro rfl; rw [Finset.card_univ] at h; omega
    obtain ⟨i, hi, w, _, hw, hadj⟩ := hc S (Finset.subset_univ S) hS hne
    have h1 := ih (insert w S) (Finset.insert_nonempty _ _) (by
      rw [Finset.card_insert_of_notMem hw]; omega)
    rw [W_insert hw, Finset.card_insert_of_notMem hw] at h1
    have h2 := deg_pos hi hadj.symm
    omega

lemma excess_two (hc : Conn G Finset.univ) (hE : W G Finset.univ ≤ 2 * Fintype.card V + 2)
    (S T : Finset V) (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T) :
    W G S + W G T ≤ 2 * S.card + 2 * T.card := by
  induction h : Fintype.card V - S.card generalizing S with
  | zero =>
    have h1 : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    obtain ⟨t, ht⟩ := hT
    exact absurd (h1 ▸ Finset.mem_univ t) (Finset.disjoint_right.1 hd ht)
  | succ m ih =>
    have hne : S ≠ Finset.univ := by rintro rfl; rw [Finset.card_univ] at h; omega
    obtain ⟨i, hi, w, _, hw, hadj⟩ := hc S (Finset.subset_univ S) hS hne
    by_cases hwT : w ∈ T
    · have h1 := W_union_ge hd hi hwT hadj
      have h2 := excess_mono hc (S ∪ T) (hS.mono Finset.subset_union_left)
      rw [Finset.card_union_of_disjoint hd] at h2
      omega
    · have h1 := ih (insert w S) (Finset.insert_nonempty _ _)
        (Finset.disjoint_insert_left.2 ⟨hwT, hd⟩) (by
        rw [Finset.card_insert_of_notMem hw]; omega)
      rw [W_insert hw, Finset.card_insert_of_notMem hw] at h1
      have h2 := deg_pos hi hadj.symm
      omega

lemma excess_three (hc : Conn G Finset.univ) (hE : W G Finset.univ ≤ 2 * Fintype.card V + 2)
    (S T U : Finset V) (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) (hST : Disjoint S T)
    (hSU : Disjoint S U) (hTU : Disjoint T U) :
    W G S + W G T + W G U + 2 ≤ 2 * S.card + 2 * T.card + 2 * U.card := by
  induction h : Fintype.card V - S.card generalizing S with
  | zero =>
    have h1 : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    obtain ⟨t, ht⟩ := hT
    exact absurd (h1 ▸ Finset.mem_univ t) (Finset.disjoint_right.1 hST ht)
  | succ m ih =>
    have hne : S ≠ Finset.univ := by rintro rfl; rw [Finset.card_univ] at h; omega
    obtain ⟨i, hi, w, _, hw, hadj⟩ := hc S (Finset.subset_univ S) hS hne
    by_cases hwT : w ∈ T
    · have h1 := W_union_ge hST hi hwT hadj
      have h2 := excess_two hc hE (S ∪ T) U (hS.mono Finset.subset_union_left) hU
        (Finset.disjoint_union_left.2 ⟨hSU, hTU⟩)
      rw [Finset.card_union_of_disjoint hST] at h2
      omega
    · by_cases hwU : w ∈ U
      · have h1 := W_union_ge hSU hi hwU hadj
        have h2 := excess_two hc hE (S ∪ U) T (hS.mono Finset.subset_union_left) hT
          (Finset.disjoint_union_left.2 ⟨hST, hTU.symm⟩)
        rw [Finset.card_union_of_disjoint hSU] at h2
        omega
      · have h1 := ih (insert w S) (Finset.insert_nonempty _ _)
          (Finset.disjoint_insert_left.2 ⟨hwT, hST⟩) (Finset.disjoint_insert_left.2 ⟨hwU, hSU⟩) (by
          rw [Finset.card_insert_of_notMem hw]; omega)
        rw [W_insert hw, Finset.card_insert_of_notMem hw] at h1
        have h2 := deg_pos hi hadj.symm
        omega

lemma conn_of_connected (h : G.Connected) : Conn G Finset.univ := by
  intro A _ ⟨a, ha⟩ hne
  by_contra hcon
  apply hne
  rw [Finset.eq_univ_iff_forall]
  intro b
  obtain ⟨p⟩ := h.preconnected a b
  induction p with
  | nil => exact ha
  | @cons u v w huv p ih =>
    refine ih ?_
    by_contra hv
    exact hcon ⟨u, ha, v, Finset.mem_univ v, hv, huv⟩

lemma W_univ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {m : ℕ}
    (h : H.edgeSet.ncard = m) : W H Finset.univ = 2 * m := by
  have h1 : ∀ v, deg H Finset.univ v = H.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  unfold W
  simp only [h1]
  rw [H.sum_degrees_eq_twice_card_edges, ← h, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-! ### Two-colourings and parity -/

/-- `χ` is a proper two-colouring on `S`. -/
def Proper (G : SimpleGraph V) (χ : V → Bool) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → χ i ≠ χ j

omit [Fintype V] [DecidableRel G.Adj] in
lemma Proper.insert {χ : V → Bool} {S : Finset V} (h : Proper G χ S) {w : V} (hw : w ∉ S) (t : Bool)
    (ht : ∀ i ∈ S, G.Adj w i → χ i = !t) : Proper G (Function.update χ w t) (insert w S) := by
  intro i hi j hj hadj
  by_cases hiw : i = w
  · by_cases hjw : j = w
    · rw [hiw, hjw] at hadj; exact absurd hadj (G.loopless.irrefl _)
    · have hj' := (Finset.mem_insert.1 hj).resolve_left hjw
      rw [hiw] at hadj ⊢
      rw [Function.update_self, Function.update_of_ne hjw, ht j hj' hadj]
      cases t <;> simp
  · have hi' := (Finset.mem_insert.1 hi).resolve_left hiw
    by_cases hjw : j = w
    · rw [hjw] at hadj ⊢
      rw [Function.update_self, Function.update_of_ne hiw, ht i hi' hadj.symm]
      cases t <;> simp
    · have hj' := (Finset.mem_insert.1 hj).resolve_left hjw
      rw [Function.update_of_ne hiw, Function.update_of_ne hjw]
      exact h i hi' j hj' hadj

lemma color_ext (hc : Conn G Finset.univ) (S : Finset V) (hS : S.Nonempty) (χ : V → Bool)
    (hχ : Proper G χ S) (hW : W G Finset.univ + 2 * S.card ≤ W G S + 2 * Fintype.card V) :
    ∃ χ', Proper G χ' Finset.univ := by
  induction h : Fintype.card V - S.card generalizing S χ with
  | zero =>
    have h1 : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    exact ⟨χ, h1 ▸ hχ⟩
  | succ m ih =>
    have hne : S ≠ Finset.univ := by rintro rfl; rw [Finset.card_univ] at h; omega
    obtain ⟨i, hi, w, _, hw, hadj⟩ := hc S (Finset.subset_univ S) hS hne
    have h1 := excess_mono hc (insert w S) (Finset.insert_nonempty _ _)
    have h2 := deg_pos hi hadj.symm
    have h3 := Finset.card_insert_of_notMem hw
    have h4 := W_insert (G := G) hw
    have h5 : deg G S w ≤ 1 := by omega
    refine ih (insert w S) (Finset.insert_nonempty _ _) (Function.update χ w (!χ i))
      (hχ.insert hw _ ?_) (by omega) (by omega)
    intro j hj hwj
    rw [deg_le_one h5 hi hadj.symm hj hwj, Bool.not_not]

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.color {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) (χ : V → Bool)
    (hχ : Proper G χ K) : ∃ χ', (∀ w ∈ K, χ' w = χ w) ∧ Proper G χ' S ∧
      χ' a = (if Even k then χ v else !χ v) := by
  induction h with
  | nil h => exact ⟨χ, fun _ _ => rfl, hχ, by simp⟩
  | @cons S b k a h ha hab hu ih =>
    obtain ⟨χ', h1, h2, h3⟩ := ih
    refine ⟨Function.update χ' a (!χ' b), ?_, h2.insert ha _ ?_, ?_⟩
    · intro w hw
      rw [Function.update_of_ne (by rintro rfl; exact ha (h.sub hw)), h1 w hw]
    · intro i hi hai
      rw [hu i hi hai, Bool.not_not]
    · rw [Function.update_self, h3]
      by_cases hk : Even k
      · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, this]
      · have : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, this]

omit [Fintype V] in
/-- A walk that avoids the edge `pq` alternates colours if the colouring is proper off `pq`. -/
lemma walk_parity {χ : V → Bool} {p q : V}
    (hχ : ∀ i j, G.Adj i j → s(i, j) ≠ s(p, q) → χ i ≠ χ j) {i j : V} (w : G.Walk i j)
    (hw : s(p, q) ∉ w.edges) : χ j = (if Even w.length then χ i else !χ i) := by
  induction w with
  | nil => simp
  | @cons u v t huv w ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hw
    have h1 := hχ u v huv (fun e => hw.1 e.symm)
    rw [ih hw.2, SimpleGraph.Walk.length_cons]
    have h2 : χ v = !χ u := by
      revert h1; cases χ u <;> cases χ v <;> simp
    by_cases hk : Even w.length
    · have : ¬ Even (w.length + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, this, h2]
    · have : Even (w.length + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, this, h2]

/-- A proper colouring of everything excludes odd closed walks. -/
lemma no_odd {χ : V → Bool} (hχ : Proper G χ Finset.univ) {u : V} (c : G.Walk u u)
    (hc : Odd c.length) : False := by
  have key : ∀ {i j : V} (w : G.Walk i j), χ j = (if Even w.length then χ i else !χ i) := by
    intro i j w
    induction w with
    | nil => simp
    | @cons u v t huv w ih =>
      have h1 := hχ u (Finset.mem_univ _) v (Finset.mem_univ _) huv
      rw [ih, SimpleGraph.Walk.length_cons]
      have h2 : χ v = !χ u := by
        revert h1; cases χ u <;> cases χ v <;> simp
      by_cases hk : Even w.length
      · have : ¬ Even (w.length + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, this, h2]
      · have : Even (w.length + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, this, h2]
  have h := key c
  rw [if_neg (Nat.not_even_iff_odd.2 hc)] at h
  revert h; cases χ u <;> simp

/-! ### Loops -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma Conn.insert {S : Finset V} (h : Conn G S) {a b : V} (hb : b ∈ S) (hab : G.Adj a b)
    (ha : a ∉ S) : Conn G (insert a S) := by
  intro A hA hne hA'
  by_cases haA : a ∈ A
  · by_cases h0 : (A.erase a).Nonempty
    · have h1 : A.erase a ⊆ S := fun i hi =>
        (Finset.mem_insert.1 (hA (Finset.mem_of_mem_erase hi))).resolve_left (Finset.mem_erase.1 hi).1
      have h2 : A.erase a ≠ S := by
        rintro h2; apply hA'; rw [← h2, Finset.insert_erase haA]
      obtain ⟨i, hi, j, hj, hjA, hadj⟩ := h _ h1 h0 h2
      have hja : j ≠ a := by rintro rfl; exact ha hj
      exact ⟨i, Finset.mem_of_mem_erase hi, j, Finset.mem_insert_of_mem hj,
        fun h' => hjA (Finset.mem_erase.2 ⟨hja, h'⟩), hadj⟩
    · refine ⟨a, haA, b, Finset.mem_insert_of_mem hb, fun h' => h0 ⟨b, ?_⟩, hab⟩
      exact Finset.mem_erase.2 ⟨hab.ne', h'⟩
  · have h1 : A ⊆ S := fun i hi =>
      (Finset.mem_insert.1 (hA hi)).resolve_left (by rintro rfl; exact haA hi)
    by_cases h2 : A = S
    · exact ⟨b, h2 ▸ hb, a, Finset.mem_insert_self _ _, haA, hab.symm⟩
    · obtain ⟨i, hi, j, hj, hjA, hadj⟩ := h A h1 hne h2
      exact ⟨i, hi, j, Finset.mem_insert_of_mem hj, hjA, hadj⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.conn {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) (hK : Conn G K) :
    Conn G S := by
  induction h with
  | nil h => exact hK
  | cons a h ha hab _ ih => exact ih.insert h.a_mem hab ha

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma conn_single (z : V) : Conn G {z} := by
  intro A hA hne hA'
  exact absurd ((Finset.subset_singleton_iff.1 hA).resolve_left hne.ne_empty) hA'

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma walk_prop (Q : V → Prop) {i j : V} (w : G.Walk i j)
    (h : ∀ a b, s(a, b) ∈ w.edges → (Q a ↔ Q b)) : ∀ y ∈ w.support, (Q i ↔ Q y) := by
  induction w with
  | nil => intro y hy; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; rw [hy]
  | @cons u v t huv w ih =>
    intro y hy
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · have h1 := h u v (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self)
      exact h1.trans (ih (fun a b hab => h a b (by
        rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hab)) y hy)

omit [Fintype V] in
/-- A two-regular connected set has at least two edges across every cut. -/
lemma second_edge {C : Finset V} (hdeg : ∀ w ∈ C, deg G C w = 2) (B : Finset V)
    (hB : B ⊆ C) {p q : V} (hp : p ∈ B) (hq : q ∈ C) (hqB : q ∉ B) (hpq : G.Adj p q) :
    ∃ i ∈ B, ∃ j ∈ C, j ∉ B ∧ G.Adj i j ∧ ¬ (i = p ∧ j = q) := by
  by_contra hcon0
  have hcon : ∀ i ∈ B, ∀ j ∈ C, j ∉ B → G.Adj i j → i = p ∧ j = q := by
    intro i hi j hj hjB hadj
    by_contra h
    exact hcon0 ⟨i, hi, j, hj, hjB, hadj, h⟩
  have hd : Disjoint B (C \ B) := Finset.disjoint_sdiff
  have h1 : ∑ i ∈ B, deg G C i = 2 * B.card := by
    rw [Finset.sum_congr rfl (fun i hi => hdeg i (hB hi)), Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ B, deg G C i = W G B + ∑ i ∈ B, deg G (C \ B) i := by
    unfold W
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← deg_union hd, Finset.union_sdiff_of_subset hB]
  have h3 : ∑ i ∈ B, deg G (C \ B) i = 1 := by
    rw [Finset.sum_eq_single p]
    · unfold deg
      rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact (hcon p hp j h4 h5 h6).2
      · rintro rfl; exact ⟨⟨hq, hqB⟩, hpq⟩
    · intro i hi hip
      refine deg_eq_zero fun j hj hadj => ?_
      obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hj
      exact hip (hcon i hi j h4 h5 hadj).1
    · intro h; exact absurd hp h
  have h4 := W_even (G := G) B
  rw [h1, h3] at h2
  obtain ⟨r, hr⟩ := h4
  omega

/-- If a cycle set `C₁` is properly two-coloured, every odd closed walk uses every edge of any
other cycle set `C₂`. -/
lemma odd_uses (hc : Conn G Finset.univ) (hE : W G Finset.univ ≤ 2 * Fintype.card V + 2)
    {C₁ C₂ : Finset V} (h1 : W G C₁ = 2 * C₁.card) (hne : C₁.Nonempty) {χ : V → Bool}
    (hχ : Proper G χ C₁) (hdeg : ∀ w ∈ C₂, deg G C₂ w = 2)
    (hcap : ∀ p ∈ C₁, ∀ q ∈ C₁, p ∈ C₂ → q ∈ C₂ → p = q) {p q : V} (hp : p ∈ C₂) (hq : q ∈ C₂)
    (hpq : G.Adj p q) {u : V} (c : G.Walk u u) (hodd : Odd c.length) : s(p, q) ∈ c.edges := by
  classical
  by_contra hcon
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, H = G.deleteEdges {s(p, q)} := ⟨_, rfl⟩
  have hadj : ∀ i j, H.Adj i j ↔ G.Adj i j ∧ s(i, j) ≠ s(p, q) := by
    intro i j; rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  -- `H` is still connected
  have hcH : Conn H Finset.univ := by
    intro A hA hAne hA'
    obtain ⟨i, hi, j, hj, hjA, hij⟩ := hc A hA hAne hA'
    by_cases he : s(i, j) = s(p, q)
    · have hB : A ∩ C₂ ⊆ C₂ := Finset.inter_subset_right
      have key : ∀ p' q', p' ∈ A → p' ∈ C₂ → q' ∈ C₂ → q' ∉ A → G.Adj p' q' →
          s(p', q') = s(p, q) → ∃ i ∈ A, ∃ j ∈ Finset.univ, j ∉ A ∧ H.Adj i j := by
        intro p' q' h2 h3 h4 h5 h6 h7
        obtain ⟨i', hi', j', hj', hj'B, h8, h9⟩ := second_edge hdeg (A ∩ C₂) hB
          (Finset.mem_inter.2 ⟨h2, h3⟩) h4 (fun h => h5 (Finset.mem_inter.1 h).1) h6
        have hi'A := (Finset.mem_inter.1 hi').1
        have hj'A : j' ∉ A := fun h => hj'B (Finset.mem_inter.2 ⟨h, hj'⟩)
        refine ⟨i', hi'A, j', Finset.mem_univ _, hj'A, (hadj _ _).2 ⟨h8, ?_⟩⟩
        rw [← h7]
        intro h10
        rcases Sym2.eq_iff.1 h10 with h | h
        · exact h9 h
        · exact hj'A (h.2 ▸ h2)
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key i j hi hp hq hjA hij rfl
      · exact key i j hi hq hp hjA hij he
    · exact ⟨i, hi, j, hj, hjA, (hadj _ _).2 ⟨hij, he⟩⟩
  have hle : ∀ (S : Finset V) w, deg H S w ≤ deg G S w := by
    intro S w
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨h2, ((hadj _ _).1 h3).1⟩
  have hlt : W H Finset.univ < W G Finset.univ := by
    refine Finset.sum_lt_sum (fun w _ => hle _ w) ⟨p, Finset.mem_univ _, ?_⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun h => ?_⟩)
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨h2, ((hadj _ _).1 h3).1⟩
    · have h2 : q ∈ Finset.univ.filter (G.Adj p) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq⟩
      rw [← h] at h2
      exact ((hadj _ _).1 (Finset.mem_filter.1 h2).2).2 rfl
  have hW1 : W H C₁ = W G C₁ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold deg
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    rw [hadj]
    refine ⟨fun h => h.1, fun h => ⟨h, fun he => ?_⟩⟩
    have hij : i = j := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcap i hi j hj hp hq
      · exact hcap i hi j hj hq hp
    exact G.loopless.irrefl _ (hij ▸ h)
  obtain ⟨a, ha⟩ := W_even (G := H) Finset.univ
  obtain ⟨b, hb⟩ := W_even (G := G) Finset.univ
  obtain ⟨χ', hχ'⟩ := color_ext hcH C₁ hne χ
    (fun i hi j hj hij => hχ i hi j hj ((hadj _ _).1 hij).1) (by omega)
  have h := walk_parity (χ := χ')
    (fun i j h2 h3 => hχ' i (Finset.mem_univ _) j (Finset.mem_univ _) ((hadj _ _).2 ⟨h2, h3⟩)) c hcon
  rw [if_neg (Nat.not_even_iff_odd.2 hodd)] at h
  revert h; cases χ' u <;> simp

/-- With two different odd cycles in the graph, no cycle set next to another one is even. -/
lemma loop_contra (hc : Conn G Finset.univ) (hE : W G Finset.univ ≤ 2 * Fintype.card V + 2)
    {C₁ C₂ : Finset V} (h1 : W G C₁ = 2 * C₁.card) (hne : C₁.Nonempty) {χ : V → Bool}
    (hχ : Proper G χ C₁) (hdeg : ∀ w ∈ C₂, deg G C₂ w = 2) (hne2 : C₂.Nonempty)
    (hcap : ∀ p ∈ C₁, ∀ q ∈ C₁, p ∈ C₂ → q ∈ C₂ → p = q)
    {u v : V} (c : G.Walk u u) (d : G.Walk v v) (hcy : c.IsCycle) (hco : Odd c.length)
    (hdo : Odd d.length) (e : Sym2 V) (hec : e ∈ c.edges) (hed : e ∉ d.edges) : False := by
  have hu1 := fun {p q : V} (hp : p ∈ C₂) (hq : q ∈ C₂) (hpq : G.Adj p q) =>
    odd_uses hc hE h1 hne hχ hdeg hcap hp hq hpq c hco
  have hu2 := fun {p q : V} (hp : p ∈ C₂) (hq : q ∈ C₂) (hpq : G.Adj p q) =>
    odd_uses hc hE h1 hne hχ hdeg hcap hp hq hpq d hdo
  -- along `c`, membership in `C₂` does not change
  have hstep : ∀ a b, s(a, b) ∈ c.edges → a ∈ C₂ → b ∈ C₂ := by
    intro a b hab ha
    obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.1 (hdeg a ha)
    have hx := Finset.mem_filter.1 (hN ▸ Finset.mem_insert_self x {y} : x ∈ C₂.filter (G.Adj a))
    have hy := Finset.mem_filter.1
      (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y) : y ∈ C₂.filter (G.Adj a))
    have hsup : a ∈ c.support := c.fst_mem_support_of_mem_edges hab
    have h2 := hcy.ncard_neighborSet_toSubgraph_eq_two hsup
    obtain ⟨x', y', hxy', hN'⟩ := Set.ncard_eq_two.1 h2
    have m : ∀ z, s(a, z) ∈ c.edges ↔ z = x' ∨ z = y' := by
      intro z
      rw [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, ← SimpleGraph.Subgraph.mem_neighborSet, hN']
      simp
    have mx := (m x).1 (hu1 ha hx.1 hx.2)
    have my := (m y).1 (hu1 ha hy.1 hy.2)
    have mb := (m b).1 hab
    have : b = x ∨ b = y := by
      rcases mx with rfl | rfl <;> rcases my with rfl | rfl <;> rcases mb with rfl | rfl <;> simp_all
    rcases this with rfl | rfl
    · exact hx.1
    · exact hy.1
  have hiff : ∀ y ∈ c.support, (u ∈ C₂ ↔ y ∈ C₂) :=
    walk_prop (fun x => x ∈ C₂) c (fun a b hab =>
      ⟨hstep a b hab, hstep b a (by rw [Sym2.eq_swap]; exact hab)⟩)
  obtain ⟨w, hw⟩ := hne2
  obtain ⟨x, y, _, hN⟩ := Finset.card_eq_two.1 (hdeg w hw)
  have hx := Finset.mem_filter.1 (hN ▸ Finset.mem_insert_self x {y} : x ∈ C₂.filter (G.Adj w))
  have hwc : w ∈ c.support := c.fst_mem_support_of_mem_edges (hu1 hw hx.1 hx.2)
  have hall : ∀ y ∈ c.support, y ∈ C₂ := fun y hy => (hiff y hy).1 ((hiff w hwc).2 hw)
  induction e with
  | _ i j =>
    exact hed (hu2 (hall i (c.fst_mem_support_of_mem_edges hec))
      (hall j (c.snd_mem_support_of_mem_edges hec)) (c.adj_of_mem_edges hec))

end Bicyclic
