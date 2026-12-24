import OMAReductions.R_bicyclic_graph_maximal_energy_R1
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

lemma uni_le_dumbbell (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (q + 1)^3*(q^3 + 1)^2
      ≤ (q + 1)*(q^3 + 1)^2*(q^2 + 3*q + 1) := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      1 * (q ^ 1 * r ^ 7) + 8 * (q ^ 2 * r ^ 6) + 27 * (q ^ 3 * r ^ 5) + 52 * (q ^ 4 * r ^ 4) + 65
      * (q ^ 5 * r ^ 3) + 54 * (q ^ 6 * r ^ 2) + 28 * (q ^ 7 * r ^ 1) + 8 * (q ^ 8 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q + 1)*(q^3 + 1)^2*(q^2 + 3*q + 1))
      - ((q + 1)^3*(q^3 + 1)^2) =
      1 * (q ^ 1 * (1 - q) ^ 7) + 8 * (q ^ 2 * (1 - q) ^ 6) + 27 * (q ^ 3 * (1 - q) ^ 5) + 52 * (q
      ^ 4 * (1 - q) ^ 4) + 65 * (q ^ 5 * (1 - q) ^ 3) + 54 * (q ^ 6 * (1 - q) ^ 2) + 28 * (q ^ 7 *
      (1 - q) ^ 1) + 8 * (q ^ 8 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma dumbbell_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (q + 1)*(q^3 + 1)^2*(q^2 + 3*q + 1)
      ≤ (q^3 + 1)^2*(q^3 + 2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      1 * (q ^ 3 * r ^ 9) + 13 * (q ^ 4 * r ^ 8) + 68 * (q ^ 5 * r ^ 7) + 199 * (q ^ 6 * r ^ 6) +
      376 * (q ^ 7 * r ^ 5) + 491 * (q ^ 8 * r ^ 4) + 451 * (q ^ 9 * r ^ 3) + 286 * (q ^ 10 * r ^
      2) + 116 * (q ^ 11 * r ^ 1) + 24 * (q ^ 12 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^2*(q^3 + 2*q + 1)^2)
      - ((q + 1)*(q^3 + 1)^2*(q^2 + 3*q + 1)) =
      1 * (q ^ 3 * (1 - q) ^ 9) + 13 * (q ^ 4 * (1 - q) ^ 8) + 68 * (q ^ 5 * (1 - q) ^ 7) + 199 *
      (q ^ 6 * (1 - q) ^ 6) + 376 * (q ^ 7 * (1 - q) ^ 5) + 491 * (q ^ 8 * (1 - q) ^ 4) + 451 * (q
      ^ 9 * (1 - q) ^ 3) + 286 * (q ^ 10 * (1 - q) ^ 2) + 116 * (q ^ 11 * (1 - q) ^ 1) + 24 * (q ^
      12 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma eight_real_nonneg (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0
      ≤ -q^6*(q + 3) - q^3*(2 - 2*q) + 3*q + 1 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      1 * (q ^ 0 * r ^ 7) + 10 * (q ^ 1 * r ^ 6) + 39 * (q ^ 2 * r ^ 5) + 78 * (q ^ 3 * r ^ 4) +
      89 * (q ^ 4 * r ^ 3) + 60 * (q ^ 5 * r ^ 2) + 20 * (q ^ 6 * r ^ 1) := by
    intro r hr
    positivity
  have key : (-q^6*(q + 3) - q^3*(2 - 2*q) + 3*q + 1)
      - (0) =
      1 * (q ^ 0 * (1 - q) ^ 7) + 10 * (q ^ 1 * (1 - q) ^ 6) + 39 * (q ^ 2 * (1 - q) ^ 5) + 78 *
      (q ^ 3 * (1 - q) ^ 4) + 89 * (q ^ 4 * (1 - q) ^ 3) + 60 * (q ^ 5 * (1 - q) ^ 2) + 20 * (q ^
      6 * (1 - q) ^ 1) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma eight_le_dumbbell (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (q + 1)^2*(16*q^3*(q + 1)^2*(q^3 + 1)^2 + (3*q + 1)^2)
      ≤ (q + 1)^2*(q^3 + 1)^4*(q^2 + 3*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 2 * r ^ 41) + 80 * (q ^ 3 * r ^ 40) + 1543 * (q ^ 4 * r ^ 39) + 19105 * (q ^ 5 * r
      ^ 38) + 170534 * (q ^ 6 * r ^ 37) + 1168016 * (q ^ 7 * r ^ 36) + 6377267 * (q ^ 8 * r ^ 35)
      + 28454469 * (q ^ 9 * r ^ 34) + 105457302 * (q ^ 10 * r ^ 33) + 327910554 * (q ^ 11 * r ^
      32) + 859257243 * (q ^ 12 * r ^ 31) + 1894583037 * (q ^ 13 * r ^ 30) + 3481207247 * (q ^ 14
      * r ^ 29) + 5207302359 * (q ^ 15 * r ^ 28) + 6018777059 * (q ^ 16 * r ^ 27) + 4720107713 *
      (q ^ 17 * r ^ 26) + 1627810292 * (q ^ 18 * r ^ 25) + 961697580 * (q ^ 19 * r ^ 24) +
      12160241065 * (q ^ 20 * r ^ 23) + 47700675775 * (q ^ 21 * r ^ 22) + 116616119265 * (q ^ 22 *
      r ^ 21) + 216459510725 * (q ^ 23 * r ^ 20) + 329265023225 * (q ^ 24 * r ^ 19) + 425933869035
      * (q ^ 25 * r ^ 18) + 478168783150 * (q ^ 26 * r ^ 17) + 471400802842 * (q ^ 27 * r ^ 16) +
      410914707105 * (q ^ 28 * r ^ 15) + 317865475783 * (q ^ 29 * r ^ 14) + 218482624105 * (q ^ 30
      * r ^ 13) + 133348635169 * (q ^ 31 * r ^ 12) + 72097682201 * (q ^ 32 * r ^ 11) + 34389880947
      * (q ^ 33 * r ^ 10) + 14385492614 * (q ^ 34 * r ^ 9) + 5234444272 * (q ^ 35 * r ^ 8) +
      1638936404 * (q ^ 36 * r ^ 7) + 435246108 * (q ^ 37 * r ^ 6) + 96143137 * (q ^ 38 * r ^ 5) +
      17190547 * (q ^ 39 * r ^ 4) + 2390424 * (q ^ 40 * r ^ 3) + 242524 * (q ^ 41 * r ^ 2) + 15968
      * (q ^ 42 * r ^ 1) + 512 * (q ^ 43 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q + 1)^2*(q^3 + 1)^4*(q^2 + 3*q + 1)^2)
      - ((q + 1)^2*(16*q^3*(q + 1)^2*(q^3 + 1)^2 + (3*q + 1)^2)) =
      2 * (q ^ 2 * (1 - q) ^ 41) + 80 * (q ^ 3 * (1 - q) ^ 40) + 1543 * (q ^ 4 * (1 - q) ^ 39) +
      19105 * (q ^ 5 * (1 - q) ^ 38) + 170534 * (q ^ 6 * (1 - q) ^ 37) + 1168016 * (q ^ 7 * (1 -
      q) ^ 36) + 6377267 * (q ^ 8 * (1 - q) ^ 35) + 28454469 * (q ^ 9 * (1 - q) ^ 34) + 105457302
      * (q ^ 10 * (1 - q) ^ 33) + 327910554 * (q ^ 11 * (1 - q) ^ 32) + 859257243 * (q ^ 12 * (1 -
      q) ^ 31) + 1894583037 * (q ^ 13 * (1 - q) ^ 30) + 3481207247 * (q ^ 14 * (1 - q) ^ 29) +
      5207302359 * (q ^ 15 * (1 - q) ^ 28) + 6018777059 * (q ^ 16 * (1 - q) ^ 27) + 4720107713 *
      (q ^ 17 * (1 - q) ^ 26) + 1627810292 * (q ^ 18 * (1 - q) ^ 25) + 961697580 * (q ^ 19 * (1 -
      q) ^ 24) + 12160241065 * (q ^ 20 * (1 - q) ^ 23) + 47700675775 * (q ^ 21 * (1 - q) ^ 22) +
      116616119265 * (q ^ 22 * (1 - q) ^ 21) + 216459510725 * (q ^ 23 * (1 - q) ^ 20) +
      329265023225 * (q ^ 24 * (1 - q) ^ 19) + 425933869035 * (q ^ 25 * (1 - q) ^ 18) +
      478168783150 * (q ^ 26 * (1 - q) ^ 17) + 471400802842 * (q ^ 27 * (1 - q) ^ 16) +
      410914707105 * (q ^ 28 * (1 - q) ^ 15) + 317865475783 * (q ^ 29 * (1 - q) ^ 14) +
      218482624105 * (q ^ 30 * (1 - q) ^ 13) + 133348635169 * (q ^ 31 * (1 - q) ^ 12) +
      72097682201 * (q ^ 32 * (1 - q) ^ 11) + 34389880947 * (q ^ 33 * (1 - q) ^ 10) + 14385492614
      * (q ^ 34 * (1 - q) ^ 9) + 5234444272 * (q ^ 35 * (1 - q) ^ 8) + 1638936404 * (q ^ 36 * (1 -
      q) ^ 7) + 435246108 * (q ^ 37 * (1 - q) ^ 6) + 96143137 * (q ^ 38 * (1 - q) ^ 5) + 17190547
      * (q ^ 39 * (1 - q) ^ 4) + 2390424 * (q ^ 40 * (1 - q) ^ 3) + 242524 * (q ^ 41 * (1 - q) ^
      2) + 15968 * (q ^ 42 * (1 - q) ^ 1) + 512 * (q ^ 43 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T2_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q^8*(q + 2)^2 + q^4 + 2*q^3*(1 - q^2)*(q + 1)^2 - (2*q + 1)^2
      ≤ q^6 - q^4 + 2*q^3*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 10) + 28 * (q ^ 1 * r ^ 9) + 170 * (q ^ 2 * r ^ 8) + 592 * (q ^ 3 * r ^ 7)
      + 1314 * (q ^ 4 * r ^ 6) + 1948 * (q ^ 5 * r ^ 5) + 1959 * (q ^ 6 * r ^ 4) + 1324 * (q ^ 7 *
      r ^ 3) + 574 * (q ^ 8 * r ^ 2) + 136 * (q ^ 9 * r ^ 1) + 8 * (q ^ 10 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^6 - q^4 + 2*q^3*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)
      - (q^8*(q + 2)^2 + q^4 + 2*q^3*(1 - q^2)*(q + 1)^2 - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 10) + 28 * (q ^ 1 * (1 - q) ^ 9) + 170 * (q ^ 2 * (1 - q) ^ 8) + 592
      * (q ^ 3 * (1 - q) ^ 7) + 1314 * (q ^ 4 * (1 - q) ^ 6) + 1948 * (q ^ 5 * (1 - q) ^ 5) + 1959
      * (q ^ 6 * (1 - q) ^ 4) + 1324 * (q ^ 7 * (1 - q) ^ 3) + 574 * (q ^ 8 * (1 - q) ^ 2) + 136 *
      (q ^ 9 * (1 - q) ^ 1) + 8 * (q ^ 10 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T2_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4*(q + 1)^4*(q^7*(q + 1)^2 + 2*q^5*(q + 1)*(q^5 + 1) + q^3*(q^5 + 1)^2) + (q^6 - q^4 +
      2*q^3*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      18 * (q ^ 4 * r ^ 20) + 432 * (q ^ 5 * r ^ 19) + 4898 * (q ^ 6 * r ^ 18) + 34972 * (q ^ 7 *
      r ^ 17) + 176807 * (q ^ 8 * r ^ 16) + 674400 * (q ^ 9 * r ^ 15) + 2018114 * (q ^ 10 * r ^
      14) + 4860916 * (q ^ 11 * r ^ 13) + 9587483 * (q ^ 12 * r ^ 12) + 15661400 * (q ^ 13 * r ^
      11) + 21334888 * (q ^ 14 * r ^ 10) + 24315116 * (q ^ 15 * r ^ 9) + 23180227 * (q ^ 16 * r ^
      8) + 18418588 * (q ^ 17 * r ^ 7) + 12106994 * (q ^ 18 * r ^ 6) + 6501496 * (q ^ 19 * r ^ 5)
      + 2796123 * (q ^ 20 * r ^ 4) + 932788 * (q ^ 21 * r ^ 3) + 228498 * (q ^ 22 * r ^ 2) + 36932
      * (q ^ 23 * r ^ 1) + 2991 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (4*(q + 1)^4*(q^7*(q + 1)^2 + 2*q^5*(q + 1)*(q^5 + 1) + q^3*(q^5 + 1)^2) + (q^6 - q^4 +
      2*q^3*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)^2) =
      18 * (q ^ 4 * (1 - q) ^ 20) + 432 * (q ^ 5 * (1 - q) ^ 19) + 4898 * (q ^ 6 * (1 - q) ^ 18) +
      34972 * (q ^ 7 * (1 - q) ^ 17) + 176807 * (q ^ 8 * (1 - q) ^ 16) + 674400 * (q ^ 9 * (1 - q)
      ^ 15) + 2018114 * (q ^ 10 * (1 - q) ^ 14) + 4860916 * (q ^ 11 * (1 - q) ^ 13) + 9587483 * (q
      ^ 12 * (1 - q) ^ 12) + 15661400 * (q ^ 13 * (1 - q) ^ 11) + 21334888 * (q ^ 14 * (1 - q) ^
      10) + 24315116 * (q ^ 15 * (1 - q) ^ 9) + 23180227 * (q ^ 16 * (1 - q) ^ 8) + 18418588 * (q
      ^ 17 * (1 - q) ^ 7) + 12106994 * (q ^ 18 * (1 - q) ^ 6) + 6501496 * (q ^ 19 * (1 - q) ^ 5) +
      2796123 * (q ^ 20 * (1 - q) ^ 4) + 932788 * (q ^ 21 * (1 - q) ^ 3) + 228498 * (q ^ 22 * (1 -
      q) ^ 2) + 36932 * (q ^ 23 * (1 - q) ^ 1) + 2991 * (q ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T4_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q^4*(q^6*(q + 2)^2 + q^5 + q^2 + q) + 2*q^3*(q + 1)^2 - (2*q + 1)^2
      ≤ q^7 + q^6 + 2*q^3*(q + 1)^2 + q^3 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 12) + 32 * (q ^ 1 * r ^ 11) + 228 * (q ^ 2 * r ^ 10) + 961 * (q ^ 3 * r ^
      9) + 2679 * (q ^ 4 * r ^ 8) + 5219 * (q ^ 5 * r ^ 7) + 7301 * (q ^ 6 * r ^ 6) + 7402 * (q ^
      7 * r ^ 5) + 5406 * (q ^ 8 * r ^ 4) + 2778 * (q ^ 9 * r ^ 3) + 950 * (q ^ 10 * r ^ 2) + 184
      * (q ^ 11 * r ^ 1) + 9 * (q ^ 12 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^7 + q^6 + 2*q^3*(q + 1)^2 + q^3 + (2*q + 1)^2)
      - (q^4*(q^6*(q + 2)^2 + q^5 + q^2 + q) + 2*q^3*(q + 1)^2 - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 12) + 32 * (q ^ 1 * (1 - q) ^ 11) + 228 * (q ^ 2 * (1 - q) ^ 10) +
      961 * (q ^ 3 * (1 - q) ^ 9) + 2679 * (q ^ 4 * (1 - q) ^ 8) + 5219 * (q ^ 5 * (1 - q) ^ 7) +
      7301 * (q ^ 6 * (1 - q) ^ 6) + 7402 * (q ^ 7 * (1 - q) ^ 5) + 5406 * (q ^ 8 * (1 - q) ^ 4) +
      2778 * (q ^ 9 * (1 - q) ^ 3) + 950 * (q ^ 10 * (1 - q) ^ 2) + 184 * (q ^ 11 * (1 - q) ^ 1) +
      9 * (q ^ 12 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T4_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4*(q + 1)^4*(q^9*(q + 1)^2 + 2*q^7*(q + 1)*(q^5 + 1) + q^5*(q^5 + 1)^2) + (q^7 + q^6 +
      2*q^3*(q + 1)^2 + q^3 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 3 * r ^ 21) + 66 * (q ^ 4 * r ^ 20) + 980 * (q ^ 5 * r ^ 19) + 8853 * (q ^ 6 * r ^
      18) + 55194 * (q ^ 7 * r ^ 17) + 254597 * (q ^ 8 * r ^ 16) + 907730 * (q ^ 9 * r ^ 15) +
      2576136 * (q ^ 10 * r ^ 14) + 5939674 * (q ^ 11 * r ^ 13) + 11285697 * (q ^ 12 * r ^ 12) +
      17842248 * (q ^ 13 * r ^ 11) + 23609329 * (q ^ 14 * r ^ 10) + 26215290 * (q ^ 15 * r ^ 9) +
      24411914 * (q ^ 16 * r ^ 8) + 18988426 * (q ^ 17 * r ^ 7) + 12238882 * (q ^ 18 * r ^ 6) +
      6450896 * (q ^ 19 * r ^ 5) + 2723383 * (q ^ 20 * r ^ 4) + 891032 * (q ^ 21 * r ^ 3) + 213704
      * (q ^ 22 * r ^ 2) + 33760 * (q ^ 23 * r ^ 1) + 2672 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (4*(q + 1)^4*(q^9*(q + 1)^2 + 2*q^7*(q + 1)*(q^5 + 1) + q^5*(q^5 + 1)^2) + (q^7 + q^6 +
      2*q^3*(q + 1)^2 + q^3 + (2*q + 1)^2)^2) =
      2 * (q ^ 3 * (1 - q) ^ 21) + 66 * (q ^ 4 * (1 - q) ^ 20) + 980 * (q ^ 5 * (1 - q) ^ 19) +
      8853 * (q ^ 6 * (1 - q) ^ 18) + 55194 * (q ^ 7 * (1 - q) ^ 17) + 254597 * (q ^ 8 * (1 - q) ^
      16) + 907730 * (q ^ 9 * (1 - q) ^ 15) + 2576136 * (q ^ 10 * (1 - q) ^ 14) + 5939674 * (q ^
      11 * (1 - q) ^ 13) + 11285697 * (q ^ 12 * (1 - q) ^ 12) + 17842248 * (q ^ 13 * (1 - q) ^ 11)
      + 23609329 * (q ^ 14 * (1 - q) ^ 10) + 26215290 * (q ^ 15 * (1 - q) ^ 9) + 24411914 * (q ^
      16 * (1 - q) ^ 8) + 18988426 * (q ^ 17 * (1 - q) ^ 7) + 12238882 * (q ^ 18 * (1 - q) ^ 6) +
      6450896 * (q ^ 19 * (1 - q) ^ 5) + 2723383 * (q ^ 20 * (1 - q) ^ 4) + 891032 * (q ^ 21 * (1
      - q) ^ 3) + 213704 * (q ^ 22 * (1 - q) ^ 2) + 33760 * (q ^ 23 * (1 - q) ^ 1) + 2672 * (q ^
      24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T5_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    2*q^3*(q + 1)^2 + q^2*(q^6*(q + 2)^2 + 2*q^3 + q^2) - (2*q + 1)^2
      ≤ q^6 + 2*q^5 + 2*q^3*(q + 1)^2 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 10) + 28 * (q ^ 1 * r ^ 9) + 170 * (q ^ 2 * r ^ 8) + 592 * (q ^ 3 * r ^ 7)
      + 1315 * (q ^ 4 * r ^ 6) + 1954 * (q ^ 5 * r ^ 5) + 1974 * (q ^ 6 * r ^ 4) + 1344 * (q ^ 7 *
      r ^ 3) + 589 * (q ^ 8 * r ^ 2) + 142 * (q ^ 9 * r ^ 1) + 9 * (q ^ 10 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^6 + 2*q^5 + 2*q^3*(q + 1)^2 + (2*q + 1)^2)
      - (2*q^3*(q + 1)^2 + q^2*(q^6*(q + 2)^2 + 2*q^3 + q^2) - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 10) + 28 * (q ^ 1 * (1 - q) ^ 9) + 170 * (q ^ 2 * (1 - q) ^ 8) + 592
      * (q ^ 3 * (1 - q) ^ 7) + 1315 * (q ^ 4 * (1 - q) ^ 6) + 1954 * (q ^ 5 * (1 - q) ^ 5) + 1974
      * (q ^ 6 * (1 - q) ^ 4) + 1344 * (q ^ 7 * (1 - q) ^ 3) + 589 * (q ^ 8 * (1 - q) ^ 2) + 142 *
      (q ^ 9 * (1 - q) ^ 1) + 9 * (q ^ 10 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T5_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    16*q^5*(q + 1)^4*(q^3 + 1)^2 + (q^6 + 2*q^5 + 2*q^3*(q + 1)^2 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      4 * (q ^ 3 * r ^ 21) + 116 * (q ^ 4 * r ^ 20) + 1552 * (q ^ 5 * r ^ 19) + 12822 * (q ^ 6 * r
      ^ 18) + 73784 * (q ^ 7 * r ^ 17) + 316050 * (q ^ 8 * r ^ 16) + 1050980 * (q ^ 9 * r ^ 15) +
      2792276 * (q ^ 10 * r ^ 14) + 6049764 * (q ^ 11 * r ^ 13) + 10848169 * (q ^ 12 * r ^ 12) +
      16269624 * (q ^ 13 * r ^ 11) + 20551754 * (q ^ 14 * r ^ 10) + 21951576 * (q ^ 15 * r ^ 9) +
      19842651 * (q ^ 16 * r ^ 8) + 15142052 * (q ^ 17 * r ^ 7) + 9692004 * (q ^ 18 * r ^ 6) +
      5142096 * (q ^ 19 * r ^ 5) + 2216951 * (q ^ 20 * r ^ 4) + 751608 * (q ^ 21 * r ^ 3) + 189288
      * (q ^ 22 * r ^ 2) + 31712 * (q ^ 23 * r ^ 1) + 2672 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (16*q^5*(q + 1)^4*(q^3 + 1)^2 + (q^6 + 2*q^5 + 2*q^3*(q + 1)^2 + (2*q + 1)^2)^2) =
      4 * (q ^ 3 * (1 - q) ^ 21) + 116 * (q ^ 4 * (1 - q) ^ 20) + 1552 * (q ^ 5 * (1 - q) ^ 19) +
      12822 * (q ^ 6 * (1 - q) ^ 18) + 73784 * (q ^ 7 * (1 - q) ^ 17) + 316050 * (q ^ 8 * (1 - q)
      ^ 16) + 1050980 * (q ^ 9 * (1 - q) ^ 15) + 2792276 * (q ^ 10 * (1 - q) ^ 14) + 6049764 * (q
      ^ 11 * (1 - q) ^ 13) + 10848169 * (q ^ 12 * (1 - q) ^ 12) + 16269624 * (q ^ 13 * (1 - q) ^
      11) + 20551754 * (q ^ 14 * (1 - q) ^ 10) + 21951576 * (q ^ 15 * (1 - q) ^ 9) + 19842651 * (q
      ^ 16 * (1 - q) ^ 8) + 15142052 * (q ^ 17 * (1 - q) ^ 7) + 9692004 * (q ^ 18 * (1 - q) ^ 6) +
      5142096 * (q ^ 19 * (1 - q) ^ 5) + 2216951 * (q ^ 20 * (1 - q) ^ 4) + 751608 * (q ^ 21 * (1
      - q) ^ 3) + 189288 * (q ^ 22 * (1 - q) ^ 2) + 31712 * (q ^ 23 * (1 - q) ^ 1) + 2672 * (q ^
      24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T7_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q^5 + q^4 + 2*q^3*(q + 1)^3 - (2*q + 1)^2
      ≤ q^7*(q + 2)^2 - q^4 + 2*q^3*(q + 1)^3 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 9) + 26 * (q ^ 1 * r ^ 8) + 144 * (q ^ 2 * r ^ 7) + 448 * (q ^ 3 * r ^ 6) +
      866 * (q ^ 4 * r ^ 5) + 1081 * (q ^ 5 * r ^ 4) + 872 * (q ^ 6 * r ^ 3) + 442 * (q ^ 7 * r ^
      2) + 136 * (q ^ 8 * r ^ 1) + 24 * (q ^ 9 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^7*(q + 2)^2 - q^4 + 2*q^3*(q + 1)^3 + (2*q + 1)^2)
      - (q^5 + q^4 + 2*q^3*(q + 1)^3 - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 9) + 26 * (q ^ 1 * (1 - q) ^ 8) + 144 * (q ^ 2 * (1 - q) ^ 7) + 448 *
      (q ^ 3 * (1 - q) ^ 6) + 866 * (q ^ 4 * (1 - q) ^ 5) + 1081 * (q ^ 5 * (1 - q) ^ 4) + 872 *
      (q ^ 6 * (1 - q) ^ 3) + 442 * (q ^ 7 * (1 - q) ^ 2) + 136 * (q ^ 8 * (1 - q) ^ 1) + 24 * (q
      ^ 9 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T7_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4*(q + 1)^4*(q^5*(1 - q^2)^2 + 2*q^4*(1 - q^2) + q^3) + (q^7*(q + 2)^2 - q^4 + 2*q^3*(q +
      1)^3 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      6 * (q ^ 4 * r ^ 20) + 136 * (q ^ 5 * r ^ 19) + 1464 * (q ^ 6 * r ^ 18) + 10056 * (q ^ 7 * r
      ^ 17) + 49985 * (q ^ 8 * r ^ 16) + 192970 * (q ^ 9 * r ^ 15) + 603726 * (q ^ 10 * r ^ 14) +
      1567730 * (q ^ 11 * r ^ 13) + 3416132 * (q ^ 12 * r ^ 12) + 6263492 * (q ^ 13 * r ^ 11) +
      9646348 * (q ^ 14 * r ^ 10) + 12429364 * (q ^ 15 * r ^ 9) + 13326928 * (q ^ 16 * r ^ 8) +
      11807402 * (q ^ 17 * r ^ 7) + 8561945 * (q ^ 18 * r ^ 6) + 5012476 * (q ^ 19 * r ^ 5) +
      2321223 * (q ^ 20 * r ^ 4) + 823316 * (q ^ 21 * r ^ 3) + 211717 * (q ^ 22 * r ^ 2) + 35474 *
      (q ^ 23 * r ^ 1) + 2943 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (4*(q + 1)^4*(q^5*(1 - q^2)^2 + 2*q^4*(1 - q^2) + q^3) + (q^7*(q + 2)^2 - q^4 + 2*q^3*(q +
      1)^3 + (2*q + 1)^2)^2) =
      6 * (q ^ 4 * (1 - q) ^ 20) + 136 * (q ^ 5 * (1 - q) ^ 19) + 1464 * (q ^ 6 * (1 - q) ^ 18) +
      10056 * (q ^ 7 * (1 - q) ^ 17) + 49985 * (q ^ 8 * (1 - q) ^ 16) + 192970 * (q ^ 9 * (1 - q)
      ^ 15) + 603726 * (q ^ 10 * (1 - q) ^ 14) + 1567730 * (q ^ 11 * (1 - q) ^ 13) + 3416132 * (q
      ^ 12 * (1 - q) ^ 12) + 6263492 * (q ^ 13 * (1 - q) ^ 11) + 9646348 * (q ^ 14 * (1 - q) ^ 10)
      + 12429364 * (q ^ 15 * (1 - q) ^ 9) + 13326928 * (q ^ 16 * (1 - q) ^ 8) + 11807402 * (q ^ 17
      * (1 - q) ^ 7) + 8561945 * (q ^ 18 * (1 - q) ^ 6) + 5012476 * (q ^ 19 * (1 - q) ^ 5) +
      2321223 * (q ^ 20 * (1 - q) ^ 4) + 823316 * (q ^ 21 * (1 - q) ^ 3) + 211717 * (q ^ 22 * (1 -
      q) ^ 2) + 35474 * (q ^ 23 * (1 - q) ^ 1) + 2943 * (q ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T8_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    2*q^4*(q + 1)^3 + 2*q^4*(q^2 + q) - (2*q + 1)^2
      ≤ q^9*(q + 2)^2 + q^8 + 2*q^5*(q + 1)^3 + q^3 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 11) + 30 * (q ^ 1 * r ^ 10) + 198 * (q ^ 2 * r ^ 9) + 763 * (q ^ 3 * r ^ 8)
      + 1914 * (q ^ 4 * r ^ 7) + 3284 * (q ^ 5 * r ^ 6) + 3924 * (q ^ 6 * r ^ 5) + 3252 * (q ^ 7 *
      r ^ 4) + 1827 * (q ^ 8 * r ^ 3) + 671 * (q ^ 9 * r ^ 2) + 159 * (q ^ 10 * r ^ 1) + 25 * (q ^
      11 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^9*(q + 2)^2 + q^8 + 2*q^5*(q + 1)^3 + q^3 + (2*q + 1)^2)
      - (2*q^4*(q + 1)^3 + 2*q^4*(q^2 + q) - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 11) + 30 * (q ^ 1 * (1 - q) ^ 10) + 198 * (q ^ 2 * (1 - q) ^ 9) + 763
      * (q ^ 3 * (1 - q) ^ 8) + 1914 * (q ^ 4 * (1 - q) ^ 7) + 3284 * (q ^ 5 * (1 - q) ^ 6) + 3924
      * (q ^ 6 * (1 - q) ^ 5) + 3252 * (q ^ 7 * (1 - q) ^ 4) + 1827 * (q ^ 8 * (1 - q) ^ 3) + 671
      * (q ^ 9 * (1 - q) ^ 2) + 159 * (q ^ 10 * (1 - q) ^ 1) + 25 * (q ^ 11 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T8_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    16*q^5*(q + 1)^4 + (q^9*(q + 2)^2 + q^8 + 2*q^5*(q + 1)^3 + q^3 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      6 * (q ^ 3 * r ^ 21) + 174 * (q ^ 4 * r ^ 20) + 2336 * (q ^ 5 * r ^ 19) + 19399 * (q ^ 6 * r
      ^ 18) + 112236 * (q ^ 7 * r ^ 17) + 482803 * (q ^ 8 * r ^ 16) + 1608380 * (q ^ 9 * r ^ 15) +
      4265624 * (q ^ 10 * r ^ 14) + 9185040 * (q ^ 11 * r ^ 13) + 16289958 * (q ^ 12 * r ^ 12) +
      24048792 * (q ^ 13 * r ^ 11) + 29778332 * (q ^ 14 * r ^ 10) + 31079376 * (q ^ 15 * r ^ 9) +
      27396717 * (q ^ 16 * r ^ 8) + 20367904 * (q ^ 17 * r ^ 7) + 12692476 * (q ^ 18 * r ^ 6) +
      6546152 * (q ^ 19 * r ^ 5) + 2733048 * (q ^ 20 * r ^ 4) + 890416 * (q ^ 21 * r ^ 3) + 212764
      * (q ^ 22 * r ^ 2) + 33200 * (q ^ 23 * r ^ 1) + 2544 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (16*q^5*(q + 1)^4 + (q^9*(q + 2)^2 + q^8 + 2*q^5*(q + 1)^3 + q^3 + (2*q + 1)^2)^2) =
      6 * (q ^ 3 * (1 - q) ^ 21) + 174 * (q ^ 4 * (1 - q) ^ 20) + 2336 * (q ^ 5 * (1 - q) ^ 19) +
      19399 * (q ^ 6 * (1 - q) ^ 18) + 112236 * (q ^ 7 * (1 - q) ^ 17) + 482803 * (q ^ 8 * (1 - q)
      ^ 16) + 1608380 * (q ^ 9 * (1 - q) ^ 15) + 4265624 * (q ^ 10 * (1 - q) ^ 14) + 9185040 * (q
      ^ 11 * (1 - q) ^ 13) + 16289958 * (q ^ 12 * (1 - q) ^ 12) + 24048792 * (q ^ 13 * (1 - q) ^
      11) + 29778332 * (q ^ 14 * (1 - q) ^ 10) + 31079376 * (q ^ 15 * (1 - q) ^ 9) + 27396717 * (q
      ^ 16 * (1 - q) ^ 8) + 20367904 * (q ^ 17 * (1 - q) ^ 7) + 12692476 * (q ^ 18 * (1 - q) ^ 6)
      + 6546152 * (q ^ 19 * (1 - q) ^ 5) + 2733048 * (q ^ 20 * (1 - q) ^ 4) + 890416 * (q ^ 21 *
      (1 - q) ^ 3) + 212764 * (q ^ 22 * (1 - q) ^ 2) + 33200 * (q ^ 23 * (1 - q) ^ 1) + 2544 * (q
      ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T10_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    2*q^3*(q + 1)^2*(q^3 + 1) - (2*q + 1)^2 + (q^3 + q^2)*(q^4 + q^2)
      ≤ q^9*(q + 2)^2 + q^6 + q^5 + 2*q^3*(q + 1)^2*(q^3 + 1) + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 11) + 30 * (q ^ 1 * r ^ 10) + 198 * (q ^ 2 * r ^ 9) + 762 * (q ^ 3 * r ^ 8)
      + 1907 * (q ^ 4 * r ^ 7) + 3269 * (q ^ 5 * r ^ 6) + 3927 * (q ^ 6 * r ^ 5) + 3312 * (q ^ 7 *
      r ^ 4) + 1923 * (q ^ 8 * r ^ 3) + 735 * (q ^ 9 * r ^ 2) + 175 * (q ^ 10 * r ^ 1) + 25 * (q ^
      11 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^9*(q + 2)^2 + q^6 + q^5 + 2*q^3*(q + 1)^2*(q^3 + 1) + (2*q + 1)^2)
      - (2*q^3*(q + 1)^2*(q^3 + 1) - (2*q + 1)^2 + (q^3 + q^2)*(q^4 + q^2)) =
      2 * (q ^ 0 * (1 - q) ^ 11) + 30 * (q ^ 1 * (1 - q) ^ 10) + 198 * (q ^ 2 * (1 - q) ^ 9) + 762
      * (q ^ 3 * (1 - q) ^ 8) + 1907 * (q ^ 4 * (1 - q) ^ 7) + 3269 * (q ^ 5 * (1 - q) ^ 6) + 3927
      * (q ^ 6 * (1 - q) ^ 5) + 3312 * (q ^ 7 * (1 - q) ^ 4) + 1923 * (q ^ 8 * (1 - q) ^ 3) + 735
      * (q ^ 9 * (1 - q) ^ 2) + 175 * (q ^ 10 * (1 - q) ^ 1) + 25 * (q ^ 11 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma T10_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4*(q + 1)^4*(q^7 + 2*q^6 + q^5) + (q^9*(q + 2)^2 + q^6 + q^5 + 2*q^3*(q + 1)^2*(q^3 + 1) +
      (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      4 * (q ^ 3 * r ^ 21) + 116 * (q ^ 4 * r ^ 20) + 1566 * (q ^ 5 * r ^ 19) + 13132 * (q ^ 6 * r
      ^ 18) + 76990 * (q ^ 7 * r ^ 17) + 336656 * (q ^ 8 * r ^ 16) + 1143384 * (q ^ 9 * r ^ 15) +
      3099975 * (q ^ 10 * r ^ 14) + 6840466 * (q ^ 11 * r ^ 13) + 12456898 * (q ^ 12 * r ^ 12) +
      18907440 * (q ^ 13 * r ^ 11) + 24080629 * (q ^ 14 * r ^ 10) + 25833906 * (q ^ 15 * r ^ 9) +
      23367890 * (q ^ 16 * r ^ 8) + 17780074 * (q ^ 17 * r ^ 7) + 11304963 * (q ^ 18 * r ^ 6) +
      5932312 * (q ^ 19 * r ^ 5) + 2515632 * (q ^ 20 * r ^ 4) + 832496 * (q ^ 21 * r ^ 3) + 202508
      * (q ^ 22 * r ^ 2) + 32304 * (q ^ 23 * r ^ 1) + 2544 * (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (4*(q + 1)^4*(q^7 + 2*q^6 + q^5) + (q^9*(q + 2)^2 + q^6 + q^5 + 2*q^3*(q + 1)^2*(q^3 + 1) +
      (2*q + 1)^2)^2) =
      4 * (q ^ 3 * (1 - q) ^ 21) + 116 * (q ^ 4 * (1 - q) ^ 20) + 1566 * (q ^ 5 * (1 - q) ^ 19) +
      13132 * (q ^ 6 * (1 - q) ^ 18) + 76990 * (q ^ 7 * (1 - q) ^ 17) + 336656 * (q ^ 8 * (1 - q)
      ^ 16) + 1143384 * (q ^ 9 * (1 - q) ^ 15) + 3099975 * (q ^ 10 * (1 - q) ^ 14) + 6840466 * (q
      ^ 11 * (1 - q) ^ 13) + 12456898 * (q ^ 12 * (1 - q) ^ 12) + 18907440 * (q ^ 13 * (1 - q) ^
      11) + 24080629 * (q ^ 14 * (1 - q) ^ 10) + 25833906 * (q ^ 15 * (1 - q) ^ 9) + 23367890 * (q
      ^ 16 * (1 - q) ^ 8) + 17780074 * (q ^ 17 * (1 - q) ^ 7) + 11304963 * (q ^ 18 * (1 - q) ^ 6)
      + 5932312 * (q ^ 19 * (1 - q) ^ 5) + 2515632 * (q ^ 20 * (1 - q) ^ 4) + 832496 * (q ^ 21 *
      (1 - q) ^ 3) + 202508 * (q ^ 22 * (1 - q) ^ 2) + 32304 * (q ^ 23 * (1 - q) ^ 1) + 2544 * (q
      ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma TA_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    -q^5 - q^4 - q^3 + 2*q^2*(q + 1)^2 + q^2*(q^4*(q + 2)^2 + q^3 + q^2 + q) - (2*q + 1)^2
      ≤ q^5 + q^4 + q^3 - 2*q^2*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 8) + 24 * (q ^ 1 * r ^ 7) + 116 * (q ^ 2 * r ^ 6) + 297 * (q ^ 3 * r ^ 5) +
      444 * (q ^ 4 * r ^ 4) + 403 * (q ^ 5 * r ^ 3) + 221 * (q ^ 6 * r ^ 2) + 64 * (q ^ 7 * r ^ 1)
      + 4 * (q ^ 8 * r ^ 0) := by
    intro r hr
    positivity
  have key : (q^5 + q^4 + q^3 - 2*q^2*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)
      - (-q^5 - q^4 - q^3 + 2*q^2*(q + 1)^2 + q^2*(q^4*(q + 2)^2 + q^3 + q^2 + q) - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 8) + 24 * (q ^ 1 * (1 - q) ^ 7) + 116 * (q ^ 2 * (1 - q) ^ 6) + 297 *
      (q ^ 3 * (1 - q) ^ 5) + 444 * (q ^ 4 * (1 - q) ^ 4) + 403 * (q ^ 5 * (1 - q) ^ 3) + 221 * (q
      ^ 6 * (1 - q) ^ 2) + 64 * (q ^ 7 * (1 - q) ^ 1) + 4 * (q ^ 8 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma TA_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4*(q + 1)^4*(q^5*(q + 1)^2 + 2*q^4*(q + 1)*(q^3 + 1) + q^3*(q^3 + 1)^2) + (q^5 + q^4 + q^3 -
      2*q^2*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      4 * (q ^ 2 * r ^ 22) + 114 * (q ^ 3 * r ^ 21) + 1536 * (q ^ 4 * r ^ 20) + 13010 * (q ^ 5 * r
      ^ 19) + 77713 * (q ^ 6 * r ^ 18) + 348228 * (q ^ 7 * r ^ 17) + 1216064 * (q ^ 8 * r ^ 16) +
      3395482 * (q ^ 9 * r ^ 15) + 7719789 * (q ^ 10 * r ^ 14) + 14485232 * (q ^ 11 * r ^ 13) +
      22665537 * (q ^ 12 * r ^ 12) + 29822134 * (q ^ 13 * r ^ 11) + 33226183 * (q ^ 14 * r ^ 10) +
      31538084 * (q ^ 15 * r ^ 9) + 25634113 * (q ^ 16 * r ^ 8) + 17897758 * (q ^ 17 * r ^ 7) +
      10723391 * (q ^ 18 * r ^ 6) + 5465374 * (q ^ 19 * r ^ 5) + 2320479 * (q ^ 20 * r ^ 4) +
      789768 * (q ^ 21 * r ^ 3) + 201816 * (q ^ 22 * r ^ 2) + 34368 * (q ^ 23 * r ^ 1) + 2928 * (q
      ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (4*(q + 1)^4*(q^5*(q + 1)^2 + 2*q^4*(q + 1)*(q^3 + 1) + q^3*(q^3 + 1)^2) + (q^5 + q^4 + q^3 -
      2*q^2*(1 - q^2)*(q + 1)^2 + (2*q + 1)^2)^2) =
      4 * (q ^ 2 * (1 - q) ^ 22) + 114 * (q ^ 3 * (1 - q) ^ 21) + 1536 * (q ^ 4 * (1 - q) ^ 20) +
      13010 * (q ^ 5 * (1 - q) ^ 19) + 77713 * (q ^ 6 * (1 - q) ^ 18) + 348228 * (q ^ 7 * (1 - q)
      ^ 17) + 1216064 * (q ^ 8 * (1 - q) ^ 16) + 3395482 * (q ^ 9 * (1 - q) ^ 15) + 7719789 * (q ^
      10 * (1 - q) ^ 14) + 14485232 * (q ^ 11 * (1 - q) ^ 13) + 22665537 * (q ^ 12 * (1 - q) ^ 12)
      + 29822134 * (q ^ 13 * (1 - q) ^ 11) + 33226183 * (q ^ 14 * (1 - q) ^ 10) + 31538084 * (q ^
      15 * (1 - q) ^ 9) + 25634113 * (q ^ 16 * (1 - q) ^ 8) + 17897758 * (q ^ 17 * (1 - q) ^ 7) +
      10723391 * (q ^ 18 * (1 - q) ^ 6) + 5465374 * (q ^ 19 * (1 - q) ^ 5) + 2320479 * (q ^ 20 *
      (1 - q) ^ 4) + 789768 * (q ^ 21 * (1 - q) ^ 3) + 201816 * (q ^ 22 * (1 - q) ^ 2) + 34368 *
      (q ^ 23 * (1 - q) ^ 1) + 2928 * (q ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma TB_coef (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q^2*(q + 2)^2
      ≤ 2*(q + 1)^2 + 1 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      3 * (q ^ 0 * r ^ 4) + 16 * (q ^ 1 * r ^ 3) + 28 * (q ^ 2 * r ^ 2) + 16 * (q ^ 3 * r ^ 1) := by
    intro r hr
    positivity
  have key : (2*(q + 1)^2 + 1)
      - (q^2*(q + 2)^2) =
      3 * (q ^ 0 * (1 - q) ^ 4) + 16 * (q ^ 1 * (1 - q) ^ 3) + 28 * (q ^ 2 * (1 - q) ^ 2) + 16 *
      (q ^ 3 * (1 - q) ^ 1) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma TB_abs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    -q^5*(q + 2)^2 + q^4 + 2*q^3*(q + 1)^2 + q^3 + 2*q^2*(q + 1)^2 - (2*q + 1)^2
      ≤ -q^4 - 2*q^2*(q + 1)^2 + (2*q + 1)^2 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      2 * (q ^ 0 * r ^ 7) + 22 * (q ^ 1 * r ^ 6) + 94 * (q ^ 2 * r ^ 5) + 199 * (q ^ 3 * r ^ 4) +
      216 * (q ^ 4 * r ^ 3) + 108 * (q ^ 5 * r ^ 2) + 16 * (q ^ 6 * r ^ 1) := by
    intro r hr
    positivity
  have key : (-q^4 - 2*q^2*(q + 1)^2 + (2*q + 1)^2)
      - (-q^5*(q + 2)^2 + q^4 + 2*q^3*(q + 1)^2 + q^3 + 2*q^2*(q + 1)^2 - (2*q + 1)^2) =
      2 * (q ^ 0 * (1 - q) ^ 7) + 22 * (q ^ 1 * (1 - q) ^ 6) + 94 * (q ^ 2 * (1 - q) ^ 5) + 199 *
      (q ^ 3 * (1 - q) ^ 4) + 216 * (q ^ 4 * (1 - q) ^ 3) + 108 * (q ^ 5 * (1 - q) ^ 2) + 16 * (q
      ^ 6 * (1 - q) ^ 1) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

lemma TB_le_limit (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    16*q^3*(1 - q^2)^2*(q + 1)^4 + (-q^4 - 2*q^2*(q + 1)^2 + (2*q + 1)^2)^2
      ≤ (q^3 + 1)^4*(q^3 + 2*q + 1)^4 := by
  have pos : ∀ r : ℝ, 0 ≤ r → 0 ≤
      4 * (q ^ 2 * r ^ 22) + 104 * (q ^ 3 * r ^ 21) + 1302 * (q ^ 4 * r ^ 20) + 10480 * (q ^ 5 * r
      ^ 19) + 61048 * (q ^ 6 * r ^ 18) + 274328 * (q ^ 7 * r ^ 17) + 988421 * (q ^ 8 * r ^ 16) +
      2926056 * (q ^ 9 * r ^ 15) + 7226752 * (q ^ 10 * r ^ 14) + 15027896 * (q ^ 11 * r ^ 13) +
      26439894 * (q ^ 12 * r ^ 12) + 39429448 * (q ^ 13 * r ^ 11) + 49819156 * (q ^ 14 * r ^ 10) +
      53210160 * (q ^ 15 * r ^ 9) + 47844576 * (q ^ 16 * r ^ 8) + 35991592 * (q ^ 17 * r ^ 7) +
      22445968 * (q ^ 18 * r ^ 6) + 11450432 * (q ^ 19 * r ^ 5) + 4682112 * (q ^ 20 * r ^ 4) +
      1485952 * (q ^ 21 * r ^ 3) + 346368 * (q ^ 22 * r ^ 2) + 53248 * (q ^ 23 * r ^ 1) + 4096 *
      (q ^ 24 * r ^ 0) := by
    intro r hr
    positivity
  have key : ((q^3 + 1)^4*(q^3 + 2*q + 1)^4)
      - (16*q^3*(1 - q^2)^2*(q + 1)^4 + (-q^4 - 2*q^2*(q + 1)^2 + (2*q + 1)^2)^2) =
      4 * (q ^ 2 * (1 - q) ^ 22) + 104 * (q ^ 3 * (1 - q) ^ 21) + 1302 * (q ^ 4 * (1 - q) ^ 20) +
      10480 * (q ^ 5 * (1 - q) ^ 19) + 61048 * (q ^ 6 * (1 - q) ^ 18) + 274328 * (q ^ 7 * (1 - q)
      ^ 17) + 988421 * (q ^ 8 * (1 - q) ^ 16) + 2926056 * (q ^ 9 * (1 - q) ^ 15) + 7226752 * (q ^
      10 * (1 - q) ^ 14) + 15027896 * (q ^ 11 * (1 - q) ^ 13) + 26439894 * (q ^ 12 * (1 - q) ^ 12)
      + 39429448 * (q ^ 13 * (1 - q) ^ 11) + 49819156 * (q ^ 14 * (1 - q) ^ 10) + 53210160 * (q ^
      15 * (1 - q) ^ 9) + 47844576 * (q ^ 16 * (1 - q) ^ 8) + 35991592 * (q ^ 17 * (1 - q) ^ 7) +
      22445968 * (q ^ 18 * (1 - q) ^ 6) + 11450432 * (q ^ 19 * (1 - q) ^ 5) + 4682112 * (q ^ 20 *
      (1 - q) ^ 4) + 1485952 * (q ^ 21 * (1 - q) ^ 3) + 346368 * (q ^ 22 * (1 - q) ^ 2) + 53248 *
      (q ^ 23 * (1 - q) ^ 1) + 4096 * (q ^ 24 * (1 - q) ^ 0) := by
    ring
  have h := pos (1 - q) (by linarith)
  rw [← key] at h
  linarith

/-! ### Closed forms in `s = Y⁻¹` -/

/-- The limit function `(1+q)³ lim F(P_n^{6,6})`. -/
def limF (q : ℝ) : ℝ := (q ^ 3 + 1) ^ 2 * (q ^ 3 + 2 * q + 1) ^ 2

lemma P_closed {x s : ℝ} (hx : x * s = 1 - s ^ 2) (k : ℕ) :
    P x (k + 1) * s ^ k * (1 + s ^ 2) = s * (1 - (-s ^ 2) ^ k) ∧
    P x k * s ^ k * (1 + s ^ 2) = s ^ 2 + (-s ^ 2) ^ k := by
  induction k with
  | zero => constructor <;> simp [P] <;> ring
  | succ k ih =>
    constructor
    · calc P x (k + 2) * s ^ (k + 1) * (1 + s ^ 2)
          = (x * s) * (P x (k + 1) * s ^ k * (1 + s ^ 2)) + s * (P x k * s ^ k * (1 + s ^ 2)) := by
            rw [P_step]; ring
        _ = s * (1 - (-s ^ 2) ^ (k + 1)) := by rw [hx, ih.1, ih.2]; ring
    · calc P x (k + 1) * s ^ (k + 1) * (1 + s ^ 2)
          = s * (P x (k + 1) * s ^ k * (1 + s ^ 2)) := by ring
        _ = s ^ 2 + (-s ^ 2) ^ (k + 1) := by rw [ih.1]; ring

lemma P_closed2 {x s : ℝ} (hx : x * s = 1 - s ^ 2) (k : ℕ) :
    P x (k + 2) * s ^ k * (1 + s ^ 2) = 1 + s ^ 2 * (-s ^ 2) ^ k := by
  calc P x (k + 2) * s ^ k * (1 + s ^ 2)
      = x * (P x (k + 1) * s ^ k * (1 + s ^ 2)) + P x k * s ^ k * (1 + s ^ 2) := by
        rw [P_step]; ring
    _ = (x * s) * (1 - (-s ^ 2) ^ k) + (s ^ 2 + (-s ^ 2) ^ k) := by
        rw [(P_closed hx k).1, (P_closed hx k).2]; ring
    _ = 1 + s ^ 2 * (-s ^ 2) ^ k := by rw [hx]; ring

lemma P_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ P x k ∧ 0 ≤ P x (k + 1) := by
  induction k with
  | zero => simp [P]
  | succ k ih => exact ⟨ih.2, by rw [P_step]; exact add_nonneg (mul_nonneg hx ih.2) ih.1⟩

lemma I_pow_zero {k : ℕ} (h : k % 4 = 0) : (-Complex.I) ^ k = 1 := by
  obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  rw [pow_mul, this, one_pow]

lemma I_pow_two {k : ℕ} (h : k % 4 = 2) : (-Complex.I) ^ k = -1 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  rw [pow_add, I_pow_zero (by omega), neg_sq, Complex.I_sq, one_mul]

lemma I_pow_odd {k : ℕ} (h : k % 2 = 1) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ (-Complex.I) ^ k = ε * Complex.I := by
  rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    exact ⟨-1, by norm_num, by rw [pow_succ, I_pow_zero (by omega)]; push_cast; ring⟩
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    exact ⟨1, by norm_num, by rw [pow_succ, I_pow_two (by omega)]; push_cast; ring⟩

lemma norm_sq_add (a b : ℝ) : ‖(a : ℂ) + b * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Determinant of a cycle on `k + 2` vertices. -/
noncomputable def cyc (x : ℝ) (k : ℕ) : ℂ := x * P x (k + 3) + 2 * P x (k + 2) + 2 * (-Complex.I) ^ k

lemma cyc_real {x s : ℝ} (hx : x * s = 1 - s ^ 2) (k : ℕ) :
    (x * P x (k + 3) + 2 * P x (k + 2)) * s ^ (k + 2) = 1 + s ^ 4 * (-s ^ 2) ^ k := by
  have h1 := P_closed2 hx (k + 1)
  have h2 := P_closed2 hx k
  have h3 : (1 + s ^ 2) ≠ 0 := by positivity
  apply mul_right_cancel₀ h3
  calc (x * P x (k + 3) + 2 * P x (k + 2)) * s ^ (k + 2) * (1 + s ^ 2)
      = (x * s) * (P x (k + 1 + 2) * s ^ (k + 1) * (1 + s ^ 2))
        + 2 * s ^ 2 * (P x (k + 2) * s ^ k * (1 + s ^ 2)) := by ring
    _ = (1 + s ^ 4 * (-s ^ 2) ^ k) * (1 + s ^ 2) := by rw [hx, h1, h2]; ring

lemma cyc_odd {x s : ℝ} (hs : 0 < s) (hx : x * s = 1 - s ^ 2) {k : ℕ} (hk : k % 2 = 1) :
    ∃ r ε : ℝ, ε ^ 2 = 1 ∧ cyc x k = r + (2 * ε : ℝ) * Complex.I ∧
      r * s ^ (k + 2) = 1 - (s ^ 2) ^ (k + 2) := by
  obtain ⟨ε, h1, h2⟩ := I_pow_odd hk
  refine ⟨x * P x (k + 3) + 2 * P x (k + 2), ε, h1, ?_, ?_⟩
  · rw [cyc, h2]; push_cast; ring
  · rw [cyc_real hx, (Nat.odd_iff.2 hk).neg_pow]; ring

lemma cyc_odd_norm {x s : ℝ} (hs : 0 < s) (hx : x * s = 1 - s ^ 2) {k : ℕ} (hk : k % 2 = 1) :
    ‖cyc x k‖ * s ^ (k + 2) = 1 + (s ^ 2) ^ (k + 2) := by
  obtain ⟨r, ε, h1, h2, h3⟩ := cyc_odd hs hx hk
  have h4 : (‖cyc x k‖ * s ^ (k + 2)) ^ 2 = (1 + (s ^ 2) ^ (k + 2)) ^ 2 := by
    rw [mul_pow, h2, norm_sq_add]
    calc (r ^ 2 + (2 * ε) ^ 2) * (s ^ (k + 2)) ^ 2
        = (r * s ^ (k + 2)) ^ 2 + 4 * ε ^ 2 * (s ^ 2) ^ (k + 2) := by ring
      _ = (1 + (s ^ 2) ^ (k + 2)) ^ 2 := by rw [h3, h1]; ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h4

lemma cyc_norm {x s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    ‖cyc x k‖ * s ^ (k + 2) ≤ (1 + (s ^ 2) ^ 3) ^ 2 := by
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  have hq0 : 0 ≤ s ^ 2 := by positivity
  have h3 : 0 ≤ (s ^ 2) ^ 3 := by positivity
  by_cases ho : k % 2 = 1
  · rw [cyc_odd_norm hs hx ho]
    have : (s ^ 2) ^ (k + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
    nlinarith
  · have hr := cyc_real hx k
    have he : Even k := Nat.not_odd_iff_even.1 (fun h => ho (Nat.odd_iff.1 h))
    rw [he.neg_pow] at hr
    by_cases h2 : k = 2
    · subst h2
      have : cyc x 2 = ((x * P x (2 + 3) + 2 * P x (2 + 2) - 2 : ℝ) : ℂ) := by
        rw [cyc, I_pow_two (by norm_num)]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos (pow_pos hs (2 + 2)), ← abs_mul,
        abs_le]
      have e : (x * P x (2 + 3) + 2 * P x (2 + 2) - 2) * s ^ (2 + 2) = (1 - s ^ 4) ^ 2 := by
        rw [sub_mul, hr]; ring
      rw [e]
      have h4 : 0 ≤ s ^ 4 := by positivity
      have h5 : s ^ 4 ≤ 1 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (1 - s ^ 4)]
    · have h6 : s ^ (k + 2) ≤ (s ^ 2) ^ 3 := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hs.le hs1.le (by omega)
      have h7 : 0 < s ^ (k + 2) := pow_pos hs _
      have h8 : 0 ≤ x * P x (k + 3) + 2 * P x (k + 2) := by
        by_contra hneg
        push Not at hneg
        have : (x * P x (k + 3) + 2 * P x (k + 2)) * s ^ (k + 2) < 0 := mul_neg_of_neg_of_pos hneg h7
        rw [hr] at this
        have : 0 ≤ s ^ 4 * (s ^ 2) ^ k := by positivity
        linarith
      have h9 : ‖cyc x k‖ ≤ (x * P x (k + 3) + 2 * P x (k + 2)) + 2 := by
        have e : cyc x k = ((x * P x (k + 3) + 2 * P x (k + 2) : ℝ) : ℂ) + 2 * (-Complex.I) ^ k := by
          rw [cyc]; push_cast; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg h8, norm_mul, norm_pow, norm_neg, Complex.norm_I,
          one_pow]
        simp
      calc ‖cyc x k‖ * s ^ (k + 2) ≤ ((x * P x (k + 3) + 2 * P x (k + 2)) + 2) * s ^ (k + 2) :=
            mul_le_mul_of_nonneg_right h9 h7.le
        _ = (1 + s ^ (k + 2)) ^ 2 := by rw [add_mul, hr]; ring
        _ ≤ (1 + (s ^ 2) ^ 3) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity); linarith

/-- Dumbbells with two odd cycles. -/
lemma dumbbell_bound {x s : ℝ} (hx0 : 0 ≤ x) (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2)
    {k₁ k₂ : ℕ} (h1 : k₁ % 2 = 1) (h2 : k₂ % 2 = 1) (k : ℕ) :
    ‖(P x (k + 2) : ℂ) * (cyc x k₁ * cyc x k₂)
        + P x (k + 1) * (cyc x k₁ * P x (k₂ + 3) + P x (k₁ + 3) * cyc x k₂)
        + P x k * (P x (k₁ + 3) * P x (k₂ + 3))‖ * s ^ ((k₁ + 2) + (k₂ + 2) + k) * (1 + s ^ 2) ^ 3
      ≤ limF (s ^ 2) := by
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  have hq0 : 0 ≤ s ^ 2 := by positivity
  have key : ∀ j, j % 2 = 1 → ‖cyc x j‖ * s ^ (j + 2) ≤ 1 + (s ^ 2) ^ 3 ∧
      P x (j + 3) * s ^ (j + 2) * (1 + s ^ 2) ≤ s * (1 + (s ^ 2) ^ 3) := by
    intro j hj
    have h3 : (s ^ 2) ^ (j + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
    refine ⟨by rw [cyc_odd_norm hs hx hj]; linarith, ?_⟩
    have h4 := (P_closed hx (j + 2)).1
    rw [(Nat.odd_iff.2 (by omega) : Odd (j + 2)).neg_pow] at h4
    rw [show j + 3 = j + 2 + 1 from rfl, h4]
    nlinarith
  obtain ⟨c1, p1⟩ := key k₁ h1
  obtain ⟨c2, p2⟩ := key k₂ h2
  have n1 : 0 ≤ P x (k₁ + 3) := (P_nonneg hx0 _).1
  have n2 : 0 ≤ P x (k₂ + 3) := (P_nonneg hx0 _).1
  have n3 : 0 ≤ P x (k + 2) := (P_nonneg hx0 _).1
  have n4 : 0 ≤ P x (k + 1) := (P_nonneg hx0 _).1
  have n5 : 0 ≤ P x k := (P_nonneg hx0 _).1
  have hn : ∀ j, 0 ≤ P x j → ‖(P x j : ℂ)‖ = P x j := fun j hj => by
    rw [Complex.norm_real, Real.norm_of_nonneg hj]
  have hnorm : ‖(P x (k + 2) : ℂ) * (cyc x k₁ * cyc x k₂)
        + P x (k + 1) * (cyc x k₁ * P x (k₂ + 3) + P x (k₁ + 3) * cyc x k₂)
        + P x k * (P x (k₁ + 3) * P x (k₂ + 3))‖
      ≤ P x (k + 2) * (‖cyc x k₁‖ * ‖cyc x k₂‖)
        + P x (k + 1) * (‖cyc x k₁‖ * P x (k₂ + 3) + P x (k₁ + 3) * ‖cyc x k₂‖)
        + P x k * (P x (k₁ + 3) * P x (k₂ + 3)) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul, hn _ n3]
    · rw [norm_mul, hn _ n4]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) n4
      rw [norm_mul, norm_mul, hn _ n1, hn _ n2]
    · rw [norm_mul, norm_mul, hn _ n5, hn _ n1, hn _ n2]
  set A := 1 + (s ^ 2) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  set t := (-s ^ 2) ^ k with ht
  have e2 := P_closed2 hx k
  obtain ⟨e1, e0⟩ := P_closed hx k
  rw [← ht] at e0 e1 e2
  have ht1 : t ≤ 1 := by
    have : |t| ≤ 1 := by
      rw [ht, abs_pow, abs_neg, abs_of_nonneg hq0]
      exact pow_le_one₀ hq0 hq1
    exact (abs_le.1 this).2
  have f2 : 0 ≤ P x (k + 2) * s ^ k * (1 + s ^ 2) := by positivity
  have f1 : 0 ≤ P x (k + 1) * s ^ k * (1 + s ^ 2) := by positivity
  have f0 : 0 ≤ P x k * s ^ k * (1 + s ^ 2) := by positivity
  have g1 : (‖cyc x k₁‖ * s ^ (k₁ + 2)) * (‖cyc x k₂‖ * s ^ (k₂ + 2)) ≤ A * A :=
    mul_le_mul c1 c2 (by positivity) hA0.le
  have g2 : (‖cyc x k₁‖ * s ^ (k₁ + 2)) * (P x (k₂ + 3) * s ^ (k₂ + 2) * (1 + s ^ 2)) ≤ A * (s * A) :=
    mul_le_mul c1 p2 (by positivity) hA0.le
  have g3 : (P x (k₁ + 3) * s ^ (k₁ + 2) * (1 + s ^ 2)) * (‖cyc x k₂‖ * s ^ (k₂ + 2)) ≤ (s * A) * A :=
    mul_le_mul p1 c2 (by positivity) (by positivity)
  have g4 : (P x (k₁ + 3) * s ^ (k₁ + 2) * (1 + s ^ 2)) * (P x (k₂ + 3) * s ^ (k₂ + 2) * (1 + s ^ 2))
      ≤ (s * A) * (s * A) := mul_le_mul p1 p2 (by positivity) (by positivity)
  calc _ ≤ (P x (k + 2) * (‖cyc x k₁‖ * ‖cyc x k₂‖)
        + P x (k + 1) * (‖cyc x k₁‖ * P x (k₂ + 3) + P x (k₁ + 3) * ‖cyc x k₂‖)
        + P x k * (P x (k₁ + 3) * P x (k₂ + 3))) * s ^ ((k₁ + 2) + (k₂ + 2) + k) * (1 + s ^ 2) ^ 3 := by
        gcongr
    _ = (P x (k + 2) * s ^ k * (1 + s ^ 2)) * ((‖cyc x k₁‖ * s ^ (k₁ + 2)) * (‖cyc x k₂‖ * s ^ (k₂ + 2)))
          * (1 + s ^ 2) ^ 2
        + (P x (k + 1) * s ^ k * (1 + s ^ 2)) *
          ((‖cyc x k₁‖ * s ^ (k₁ + 2)) * (P x (k₂ + 3) * s ^ (k₂ + 2) * (1 + s ^ 2))
            + (P x (k₁ + 3) * s ^ (k₁ + 2) * (1 + s ^ 2)) * (‖cyc x k₂‖ * s ^ (k₂ + 2))) * (1 + s ^ 2)
        + (P x k * s ^ k * (1 + s ^ 2)) * ((P x (k₁ + 3) * s ^ (k₁ + 2) * (1 + s ^ 2))
            * (P x (k₂ + 3) * s ^ (k₂ + 2) * (1 + s ^ 2))) := by ring
    _ ≤ (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (A * A) * (1 + s ^ 2) ^ 2
        + (P x (k + 1) * s ^ k * (1 + s ^ 2)) * (A * (s * A) + (s * A) * A) * (1 + s ^ 2)
        + (P x k * s ^ k * (1 + s ^ 2)) * ((s * A) * (s * A)) := by gcongr
    _ = A ^ 2 * ((1 + 2 * s ^ 2) ^ 2 + (s ^ 2) ^ 3 * t) := by rw [e2, e1, e0]; ring
    _ ≤ A ^ 2 * ((1 + 2 * s ^ 2) ^ 2 + (s ^ 2) ^ 3 * 1) := by gcongr
    _ = (s ^ 2 + 1) * ((s ^ 2) ^ 3 + 1) ^ 2 * ((s ^ 2) ^ 2 + 3 * s ^ 2 + 1) := by rw [hA]; ring
    _ ≤ limF (s ^ 2) := by
        have := dumbbell_le_limit (s ^ 2) hq0 hq1
        unfold limF; exact this

lemma abs_of_sq_one (ε : ℝ) (h : ε ^ 2 = 1) : |ε| = 1 := by
  have h1 : (ε - 1) * (ε + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h | h
  · rw [show ε = 1 by linarith]; simp
  · rw [show ε = -1 by linarith]; simp

/-- Figure eights with two odd cycles. -/
lemma eight_bound {x s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2)
    {k₁ k₂ : ℕ} (h1 : k₁ % 2 = 1) (h2 : k₂ % 2 = 1) :
    ‖cyc x k₁ * P x (k₂ + 3) + P x (k₁ + 3) * cyc x k₂ - x * (P x (k₁ + 3) * P x (k₂ + 3) : ℂ)‖
      * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2) := by
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  have hq0 : 0 ≤ s ^ 2 := by positivity
  obtain ⟨r₁, ε₁, a1, a2, a3⟩ := cyc_odd hs hx h1
  obtain ⟨r₂, ε₂, b1, b2, b3⟩ := cyc_odd hs hx h2
  have p1 := (P_closed hx (k₁ + 2)).1
  have p2 := (P_closed hx (k₂ + 2)).1
  rw [(Nat.odd_iff.2 (by omega) : Odd (k₁ + 2)).neg_pow, show k₁ + 2 + 1 = k₁ + 3 from rfl] at p1
  rw [(Nat.odd_iff.2 (by omega) : Odd (k₂ + 2)).neg_pow, show k₂ + 2 + 1 = k₂ + 3 from rfl] at p2
  have hu1 : (s ^ 2) ^ (k₁ + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hu2 : (s ^ 2) ^ (k₂ + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hs3 : s ^ (k₁ + 2) ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1.le (by omega)
  have hs3' : s ^ (k₂ + 2) ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1.le (by omega)
  have hu1' : 0 ≤ (s ^ 2) ^ (k₁ + 2) := by positivity
  have hu2' : 0 ≤ (s ^ 2) ^ (k₂ + 2) := by positivity
  generalize hU1 : (s ^ 2) ^ (k₁ + 2) = u₁ at *
  generalize hU2 : (s ^ 2) ^ (k₂ + 2) = u₂ at *
  generalize P x (k₁ + 3) = π₁ at *
  generalize P x (k₂ + 3) = π₂ at *
  have hz : cyc x k₁ * π₂ + π₁ * cyc x k₂ - x * (π₁ * π₂ : ℂ)
      = ((r₁ * π₂ + π₁ * r₂ - x * (π₁ * π₂) : ℝ) : ℂ)
        + ((2 * (ε₁ * π₂ + ε₂ * π₁) : ℝ) : ℂ) * Complex.I := by
    rw [a2, b2]; push_cast; ring
  have hsne : s ≠ 0 := hs.ne'
  -- real part
  have hR : (r₁ * π₂ + π₁ * r₂ - x * (π₁ * π₂)) * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2) ^ 2
      = 1 + 3 * s ^ 2 - (1 - s ^ 2) * (u₁ + u₂) - (3 + s ^ 2) * (u₁ * u₂) := by
    apply mul_right_cancel₀ hsne
    calc (r₁ * π₂ + π₁ * r₂ - x * (π₁ * π₂)) * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2) ^ 2 * s
        = (r₁ * s ^ (k₁ + 2)) * (π₂ * s ^ (k₂ + 2) * (1 + s ^ 2)) * (1 + s ^ 2)
          + (π₁ * s ^ (k₁ + 2) * (1 + s ^ 2)) * (r₂ * s ^ (k₂ + 2)) * (1 + s ^ 2)
          - x * ((π₁ * s ^ (k₁ + 2) * (1 + s ^ 2)) * (π₂ * s ^ (k₂ + 2) * (1 + s ^ 2))) := by ring
      _ = (1 - u₁) * (s * (1 - -u₂)) * (1 + s ^ 2) + (s * (1 - -u₁)) * (1 - u₂) * (1 + s ^ 2)
          - (x * s) * (1 - -u₁) * (s * (1 - -u₂)) := by rw [a3, b3, p1, p2]; ring
      _ = _ := by rw [hx]; ring
  -- imaginary part
  have hJ : (2 * (ε₁ * π₂ + ε₂ * π₁)) * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2)
      = 2 * (ε₁ * (s ^ (k₁ + 2) * (1 + u₂)) + ε₂ * (s ^ (k₂ + 2) * (1 + u₁))) := by
    apply mul_right_cancel₀ hsne
    calc (2 * (ε₁ * π₂ + ε₂ * π₁)) * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2) * s
        = 2 * (ε₁ * (s ^ (k₁ + 2) * (π₂ * s ^ (k₂ + 2) * (1 + s ^ 2)))
          + ε₂ * (s ^ (k₂ + 2) * (π₁ * s ^ (k₁ + 2) * (1 + s ^ 2)))) := by ring
      _ = _ := by rw [p1, p2]; ring
  have abs1 := abs_of_sq_one
  have hJ' : |(2 * (ε₁ * π₂ + ε₂ * π₁)) * s ^ (k₁ + k₂ + 3) * (1 + s ^ 2)|
      ≤ 4 * s ^ 3 * (1 + (s ^ 2) ^ 3) := by
    rw [hJ, abs_mul, abs_two]
    have i1 : |ε₁ * (s ^ (k₁ + 2) * (1 + u₂))| ≤ s ^ 3 * (1 + (s ^ 2) ^ 3) := by
      rw [abs_mul, abs1 _ a1, one_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hs3 (by linarith) (by positivity) (by positivity)
    have i2 : |ε₂ * (s ^ (k₂ + 2) * (1 + u₁))| ≤ s ^ 3 * (1 + (s ^ 2) ^ 3) := by
      rw [abs_mul, abs1 _ b1, one_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hs3' (by linarith) (by positivity) (by positivity)
    have := abs_add_le (ε₁ * (s ^ (k₁ + 2) * (1 + u₂))) (ε₂ * (s ^ (k₂ + 2) * (1 + u₁)))
    linarith
  set Re := r₁ * π₂ + π₁ * r₂ - x * (π₁ * π₂)
  set Im := 2 * (ε₁ * π₂ + ε₂ * π₁)
  set S := s ^ (k₁ + k₂ + 3)
  have hR0 : 0 ≤ Re * S * (1 + s ^ 2) ^ 2 := by
    rw [hR]
    have h3 := eight_real_nonneg (s ^ 2) hq0 hq1
    have h4 : u₁ * u₂ ≤ (s ^ 2) ^ 3 * (s ^ 2) ^ 3 := mul_le_mul hu1 hu2 hu2' (by positivity)
    have h5 : (1 - s ^ 2) * (u₁ + u₂) ≤ (1 - s ^ 2) * (2 * (s ^ 2) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : (3 + s ^ 2) * (u₁ * u₂) ≤ (3 + s ^ 2) * ((s ^ 2) ^ 3 * (s ^ 2) ^ 3) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith
  have hR1 : Re * S * (1 + s ^ 2) ^ 2 ≤ 1 + 3 * s ^ 2 := by
    rw [hR]
    have h5 : 0 ≤ (1 - s ^ 2) * (u₁ + u₂) := mul_nonneg (by linarith) (by linarith)
    have h6 : 0 ≤ (3 + s ^ 2) * (u₁ * u₂) := by positivity
    linarith
  have hsq : (‖cyc x k₁ * π₂ + π₁ * cyc x k₂ - x * (π₁ * π₂ : ℂ)‖ * S * (1 + s ^ 2) ^ 3) ^ 2
      ≤ limF (s ^ 2) ^ 2 := by
    calc _ = (1 + s ^ 2) ^ 2 * (Re * S * (1 + s ^ 2) ^ 2) ^ 2
          + (1 + s ^ 2) ^ 4 * |Im * S * (1 + s ^ 2)| ^ 2 := by
          rw [mul_pow, mul_pow, hz, norm_sq_add, sq_abs]; ring
      _ ≤ (1 + s ^ 2) ^ 2 * (1 + 3 * s ^ 2) ^ 2
          + (1 + s ^ 2) ^ 4 * (4 * s ^ 3 * (1 + (s ^ 2) ^ 3)) ^ 2 := by gcongr
      _ = (s ^ 2 + 1) ^ 2 * (16 * (s ^ 2) ^ 3 * (s ^ 2 + 1) ^ 2 * ((s ^ 2) ^ 3 + 1) ^ 2
          + (3 * s ^ 2 + 1) ^ 2) := by ring
      _ ≤ (s ^ 2 + 1) ^ 2 * ((s ^ 2) ^ 3 + 1) ^ 4 * ((s ^ 2) ^ 2 + 3 * s ^ 2 + 1) ^ 2 :=
          eight_le_dumbbell (s ^ 2) hq0 hq1
      _ = ((s ^ 2 + 1) * ((s ^ 2) ^ 3 + 1) ^ 2 * ((s ^ 2) ^ 2 + 3 * s ^ 2 + 1)) ^ 2 := by ring
      _ ≤ limF (s ^ 2) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact dumbbell_le_limit (s ^ 2) hq0 hq1
  exact le_of_sq_le_sq hsq (by unfold limF; positivity)

/-! ### Theta graphs -/

lemma fin_sq {R J Rs Js L : ℝ} (h1 : R ≤ Rs) (h2 : -Rs ≤ R) (h3 : |J| ≤ Js)
    (h4 : Rs ^ 2 + Js ^ 2 ≤ L ^ 2) : R ^ 2 + J ^ 2 ≤ L ^ 2 := by
  have h5 : R ^ 2 ≤ Rs ^ 2 := sq_le_sq' h2 h1
  have h6 : J ^ 2 ≤ Js ^ 2 := by
    rw [← sq_abs J]; exact pow_le_pow_left₀ (abs_nonneg J) h3 2
  linarith

lemma J_bound {h e₂ e₃ u v u₀ v₀ X Y X₀ Y₀ : ℝ} (hh : 0 ≤ h) (he₂ : |e₂| = 1) (he₃ : |e₃| = 1)
    (hu : 0 ≤ u) (hu' : u ≤ u₀) (hv : 0 ≤ v) (hv' : v ≤ v₀) (hX : 0 ≤ X) (hX' : X ≤ X₀)
    (hY : 0 ≤ Y) (hY' : Y ≤ Y₀) :
    |2 * h * (e₂ * (u * X) + e₃ * (v * Y))| ≤ 2 * h * (u₀ * X₀ + v₀ * Y₀) := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * h)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
  rw [abs_mul e₂, abs_mul e₃, he₂, he₃, one_mul, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact add_le_add (mul_le_mul hu' hX' hX (hu.trans hu')) (mul_le_mul hv' hY' hY (hv.trans hv'))

/-- `0, l, m` with `l = 2`. -/
lemma rowA {q s b g u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hb : b = q ^ 3) (hg0 : 0 ≤ g) (hg : g ≤ q ^ 2)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 3) (hv : 0 ≤ v) (hv' : v ≤ s ^ 5) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (q + b - g) + (q * b - b * g - g * q) - (2 + q) ^ 2 * (q * b * g)
      + 2 * (-1) * q ^ 2 * (1 + q) ^ 2 * (1 - g)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + b)) + e₃ * (v * (1 + q)))) ^ 2 ≤ limF q ^ 2 := by
  subst hb
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have hg1 : 0 ≤ q ^ 2 - g := by linarith
  refine fin_sq (Rs := q ^ 5 + q ^ 4 + q ^ 3 - 2 * q ^ 2 * (1 - q ^ 2) * (q + 1) ^ 2 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by positivity) le_rfl (by positivity) le_rfl) ?_
  · have f1 : 0 ≤ q ^ 2 * (1 + q) ^ 2 * (q ^ 2 - g) := by positivity
    have f2 : 0 ≤ g * (q ^ 2 + q + q ^ 3 + (2 + q) ^ 2 * q ^ 4) := by positivity
    linarith
  · have f1 : 0 ≤ (q ^ 2 - g) * (q ^ 2 + q + q ^ 3 + (2 + q) ^ 2 * q ^ 4) := by positivity
    have f2 : 0 ≤ q ^ 2 * (1 + q) ^ 2 * g := by positivity
    have := TA_abs q h0 h1
    linarith
  · refine le_trans (le_of_eq ?_) ((TA_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `1, 1, m`. -/
lemma rowB {q s c u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ q)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 3) (hv : 0 ≤ v) (hv' : v ≤ s ^ 3) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (-q ^ 2 + -q ^ 2 + c) + (-q ^ 2 * -q ^ 2 + -q ^ 2 * c + c * -q ^ 2)
      + (2 + q) ^ 2 * (-q ^ 2 * -q ^ 2 * c) + 2 * (-1) * q ^ 2 * (1 + q) ^ 2 * (1 + c)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + -q ^ 2)) + e₃ * (v * (1 + -q ^ 2)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have hc1 : 0 ≤ q - c := by linarith
  have hq2 : 0 ≤ 1 + -q ^ 2 := by nlinarith
  have hco : 0 ≤ 1 + 2 * (1 + q) ^ 2 - (2 + q) ^ 2 * q ^ 2 := by
    have := TB_coef q h0 h1; linarith
  refine fin_sq (Rs := -q ^ 4 - 2 * q ^ 2 * (q + 1) ^ 2 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' hq2 le_rfl hq2 le_rfl) ?_
  · have f1 : 0 ≤ c * q ^ 2 * (1 + 2 * (1 + q) ^ 2 - (2 + q) ^ 2 * q ^ 2) := by positivity
    linarith
  · have f1 : 0 ≤ (q - c) * q ^ 2 * (1 + 2 * (1 + q) ^ 2 - (2 + q) ^ 2 * q ^ 2) := by positivity
    have := TB_abs q h0 h1
    linarith
  · refine le_trans (le_of_eq ?_) ((TB_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `0, l, 1` with `l ≥ 4`. -/
lemma row2 {q s b w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ q ^ 5) (hw0 : 0 ≤ w) (hw : w ≤ q ^ 3) (hσ : σ = 1 ∨ σ = -1)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 3) (hv : 0 ≤ v) (hv' : v ≤ s ^ 7) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (q + b - q ^ 2) + (q * b - b * q ^ 2 - q ^ 2 * q)
      - (2 + q) ^ 2 * (q * b * q ^ 2) + 2 * σ * w * (1 + q) ^ 2 * (1 - q ^ 2)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + b)) + e₃ * (v * (1 + q)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have hb1 : 0 ≤ q ^ 5 - b := by linarith
  have hw1 : 0 ≤ q ^ 3 - w := by linarith
  have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 - q ^ 2) * w := by positivity
  have a2 : 0 ≤ (1 + q) ^ 2 * (1 - q ^ 2) * (q ^ 3 - w) := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (1 - q ^ 2) * q ^ 3 := by positivity
  refine fin_sq (Rs := q ^ 6 - q ^ 4 + 2 * q ^ 3 * (1 - q ^ 2) * (q + 1) ^ 2 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by positivity) (by linarith : 1 + b ≤ 1 + q ^ 5)
      (by positivity) le_rfl) ?_
  · have f1 : 0 ≤ q * (q ^ 5 - b) := by positivity
    have f2 : 0 ≤ (2 + q) ^ 2 * (q * b * q ^ 2) := by positivity
    rcases hσ with rfl | rfl <;> linarith
  · have f1 : 0 ≤ (2 + q) ^ 2 * (q * (q ^ 5 - b) * q ^ 2) := by positivity
    have f2 : 0 ≤ q * b := by positivity
    have := T2_abs q h0 h1
    rcases hσ with rfl | rfl <;> linarith
  · refine le_trans (le_of_eq ?_) ((T2_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `0, l, m` with `l ≥ 4`, `m ≥ 3`. -/
lemma row4 {q s b g w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ q ^ 5) (hg0 : 0 ≤ g) (hg : g ≤ q ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ q ^ 3)
    (hσ : σ = 1 ∨ σ = -1)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 5) (hv : 0 ≤ v) (hv' : v ≤ s ^ 9) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (q + b - g) + (q * b - b * g - g * q)
      - (2 + q) ^ 2 * (q * b * g) + 2 * σ * w * (1 + q) ^ 2 * (1 - g)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + b)) + e₃ * (v * (1 + q)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have hb1 : 0 ≤ q ^ 5 - b := by linarith
  have hw1 : 0 ≤ q ^ 3 - w := by linarith
  have hg1 : 0 ≤ q ^ 4 - g := by linarith
  have hg2 : 0 ≤ 1 - g := by
    have : q ^ 4 ≤ 1 := pow_le_one₀ h0 h1
    linarith
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 - g) * w := by positivity
  have a2 : 0 ≤ (1 + q) ^ 2 * g * w := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (q ^ 3 - w) := by positivity
  have a4 : 0 ≤ (1 + q) ^ 2 * q ^ 3 := by positivity
  refine fin_sq (Rs := q ^ 7 + q ^ 6 + q ^ 3 + 2 * q ^ 3 * (q + 1) ^ 2 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by positivity) (by linarith : 1 + b ≤ 1 + q ^ 5)
      (by positivity) le_rfl) ?_
  · have f1 : 0 ≤ q * (q ^ 5 - b) := by positivity
    have f1' : 0 ≤ q ^ 2 * (q ^ 5 - b) := by positivity
    have f2 : 0 ≤ g * (q ^ 2 + q + b + (2 + q) ^ 2 * (q * b)) := by positivity
    rcases hσ with rfl | rfl <;> linarith
  · have f1 : 0 ≤ (q ^ 4 - g) * (q ^ 2 + q + q ^ 5 + (2 + q) ^ 2 * q ^ 6) := by positivity
    have f2 : 0 ≤ g * (q ^ 5 - b) := by positivity
    have f3 : 0 ≤ g * ((2 + q) ^ 2 * (q * (q ^ 5 - b))) := by positivity
    have f4 : 0 ≤ q * b := by positivity
    have f5 : 0 ≤ q ^ 2 * b := by positivity
    have f6 : 0 ≤ q ^ 3 := by positivity
    have := T4_abs q h0 h1
    rcases hσ with rfl | rfl <;> linarith
  · refine le_trans (le_of_eq ?_) ((T4_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `k, l ≥ 2` even, `m` odd. -/
lemma row5 {q s a b g w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ q ^ 3)
    (hb0 : 0 ≤ b) (hb : b ≤ q ^ 3) (hg0 : 0 ≤ g) (hg : g ≤ q ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ q ^ 3)
    (hσ : σ = 1 ∨ σ = -1)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 5) (hv : 0 ≤ v) (hv' : v ≤ s ^ 5) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (a + b - g) + (a * b - b * g - g * a)
      - (2 + q) ^ 2 * (a * b * g) + 2 * σ * w * (1 + q) ^ 2 * (1 - g)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + b)) + e₃ * (v * (1 + a)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have ha1 : 0 ≤ q ^ 3 - a := by linarith
  have hb1 : 0 ≤ q ^ 3 - b := by linarith
  have hw1 : 0 ≤ q ^ 3 - w := by linarith
  have hg1 : 0 ≤ q ^ 2 - g := by linarith
  have hg2 : 0 ≤ 1 - g := by
    have : q ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    linarith
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 - g) * w := by positivity
  have a2 : 0 ≤ (1 + q) ^ 2 * g * w := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (q ^ 3 - w) := by positivity
  have a4 : 0 ≤ (1 + q) ^ 2 * q ^ 3 := by positivity
  refine fin_sq (Rs := q ^ 6 + 2 * q ^ 5 + 2 * q ^ 3 * (q + 1) ^ 2 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by positivity) (by linarith : 1 + b ≤ 1 + q ^ 3)
      (by positivity) (by linarith : 1 + a ≤ 1 + q ^ 3)) ?_
  · have f1 : 0 ≤ q ^ 2 * (q ^ 3 - a) := by positivity
    have f1' : 0 ≤ q ^ 2 * (q ^ 3 - b) := by positivity
    have f3 : 0 ≤ q ^ 3 * (q ^ 3 - a) := by positivity
    have f4 : 0 ≤ a * (q ^ 3 - b) := by positivity
    have f2 : 0 ≤ g * (q ^ 2 + a + b + (2 + q) ^ 2 * (a * b)) := by positivity
    rcases hσ with rfl | rfl <;> linarith
  · have f1 : 0 ≤ (q ^ 2 - g) * (q ^ 2 + 2 * q ^ 3 + (2 + q) ^ 2 * q ^ 6) := by positivity
    have f2 : 0 ≤ g * (q ^ 3 - b) := by positivity
    have f2' : 0 ≤ g * (q ^ 3 - a) := by positivity
    have f3 : 0 ≤ g * ((2 + q) ^ 2 * (q ^ 3 * (q ^ 3 - a))) := by positivity
    have f3' : 0 ≤ g * ((2 + q) ^ 2 * (a * (q ^ 3 - b))) := by positivity
    have f4 : 0 ≤ a * b := by positivity
    have f5 : 0 ≤ q ^ 2 * b := by positivity
    have f6 : 0 ≤ q ^ 2 * a := by positivity
    have := T5_abs q h0 h1
    rcases hσ with rfl | rfl <;> linarith
  · refine le_trans (le_of_eq ?_) ((T5_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `1, l, 0` with `l ≥ 3`. -/
lemma row7 {q s b w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ q ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ q ^ 3) (hσ : σ = 1 ∨ σ = -1)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 3) (hv : 0 ≤ v) (hv' : v ≤ s ^ 5) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (-q ^ 2 + -b + q) + (-q ^ 2 * -b + -b * q + q * -q ^ 2)
      + (2 + q) ^ 2 * (-q ^ 2 * -b * q) + 2 * σ * w * (1 + q) ^ 2 * (1 + q)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + -b)) + e₃ * (v * (1 + -q ^ 2)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have hb1 : 0 ≤ q ^ 4 - b := by linarith
  have hw1 : 0 ≤ q ^ 3 - w := by linarith
  have hq2 : 0 ≤ 1 + -q ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 + -b := by
    have : q ^ 4 ≤ 1 := pow_le_one₀ h0 h1
    linarith
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 + q) * w := by positivity
  have a2 : 0 ≤ (1 + q) ^ 2 * (1 + q) * (q ^ 3 - w) := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (1 + q) * q ^ 3 := by positivity
  refine fin_sq (Rs := q ^ 7 * (q + 2) ^ 2 - q ^ 4 + 2 * q ^ 3 * (q + 1) ^ 3 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' hb2 (by linarith : 1 + -b ≤ 1) hq2 le_rfl) ?_
  · have f1 : 0 ≤ q * b := by positivity
    have f2 : 0 ≤ (2 + q) ^ 2 * (q ^ 3 * (q ^ 4 - b)) := by positivity
    rcases hσ with rfl | rfl <;> linarith
  · have f1 : 0 ≤ q * (q ^ 4 - b) := by positivity
    have f2 : 0 ≤ (2 + q) ^ 2 * (q ^ 3 * b) := by positivity
    have := T7_abs q h0 h1
    rcases hσ with rfl | rfl <;> linarith
  · refine le_trans (le_of_eq ?_) ((T7_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `k, l ≥ 3` odd, `m = 0`. -/
lemma row8 {q s a b w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ q ^ 4) (hb0 : 0 ≤ b) (hb : b ≤ q ^ 4) (hw0 : 0 ≤ w)
    (hσ : (σ = 1 ∧ w ≤ q ^ 5) ∨ (σ = -1 ∧ w ≤ q ^ 4))
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 5) (hv : 0 ≤ v) (hv' : v ≤ s ^ 5) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (-a + -b + q) + (-a * -b + -b * q + q * -a)
      + (2 + q) ^ 2 * (-a * -b * q) + 2 * σ * w * (1 + q) ^ 2 * (1 + q)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + -b)) + e₃ * (v * (1 + -a)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have ha1 : 0 ≤ q ^ 4 - a := by linarith
  have hb1 : 0 ≤ q ^ 4 - b := by linarith
  have h41 : q ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 + q) * w := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (1 + q) * q ^ 5 := by positivity
  have a4 : 0 ≤ (1 + q) ^ 2 * (1 + q) * q ^ 4 := by positivity
  refine fin_sq (Rs := q ^ 9 * (q + 2) ^ 2 + q ^ 8 + 2 * q ^ 5 * (q + 1) ^ 3 + q ^ 3 + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by linarith) (by linarith : 1 + -b ≤ 1) (by linarith)
      (by linarith : 1 + -a ≤ 1)) ?_
  · have f1 : 0 ≤ (q ^ 2 + q) * (a + b) := by positivity
    have f2 : 0 ≤ q ^ 4 * (q ^ 4 - a) := by positivity
    have f2' : 0 ≤ a * (q ^ 4 - b) := by positivity
    have f3 : 0 ≤ (2 + q) ^ 2 * (q * (q ^ 4 * (q ^ 4 - a))) := by positivity
    have f3' : 0 ≤ (2 + q) ^ 2 * (q * (a * (q ^ 4 - b))) := by positivity
    rcases hσ with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · have a2 : 0 ≤ (1 + q) ^ 2 * (1 + q) * (q ^ 5 - w) := mul_nonneg (by positivity) (by linarith)
      linarith
    · linarith
  · have f1 : 0 ≤ (q ^ 2 + q) * (q ^ 4 - a) := by positivity
    have f1' : 0 ≤ (q ^ 2 + q) * (q ^ 4 - b) := by positivity
    have f2 : 0 ≤ a * b := by positivity
    have f3 : 0 ≤ (2 + q) ^ 2 * (q * (a * b)) := by positivity
    have f4 : 0 ≤ q ^ 3 := by positivity
    have := T8_abs q h0 h1
    rcases hσ with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · linarith
    · have a2 : 0 ≤ (1 + q) ^ 2 * (1 + q) * (q ^ 4 - w) := mul_nonneg (by positivity) (by linarith)
      linarith
  · refine le_trans (le_of_eq ?_) ((T8_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- `k ≥ 1`, `l ≥ 3` odd, `m ≥ 2`. -/
lemma row10 {q s a b c w σ u v e₂ e₃ : ℝ} (hs : 0 ≤ s) (hq : q = s ^ 2) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ q ^ 2) (hb0 : 0 ≤ b) (hb : b ≤ q ^ 4) (hc0 : 0 ≤ c) (hc : c ≤ q ^ 3)
    (hw0 : 0 ≤ w) (hw : w ≤ q ^ 3) (hσ : σ = 1 ∨ σ = -1)
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) (hu : 0 ≤ u) (hu' : u ≤ s ^ 5) (hv : 0 ≤ v) (hv' : v ≤ s ^ 7) :
    ((1 + 2 * q) ^ 2 + q ^ 2 * (-a + -b + c) + (-a * -b + -b * c + c * -a)
      + (2 + q) ^ 2 * (-a * -b * c) + 2 * σ * w * (1 + q) ^ 2 * (1 + c)) ^ 2
      + (2 * (1 + q) ^ 2 * (e₂ * (u * (1 + -b)) + e₃ * (v * (1 + -a)))) ^ 2 ≤ limF q ^ 2 := by
  have hh : 0 ≤ (1 + q) ^ 2 := by positivity
  have ha1 : 0 ≤ q ^ 2 - a := by linarith
  have hb1 : 0 ≤ q ^ 4 - b := by linarith
  have hc1 : 0 ≤ q ^ 3 - c := by linarith
  have hw1 : 0 ≤ q ^ 3 - w := by linarith
  have h41 : q ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have h21 : q ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have a1 : 0 ≤ (1 + q) ^ 2 * (1 + c) * w := by positivity
  have a2 : 0 ≤ (1 + q) ^ 2 * (1 + c) * (q ^ 3 - w) := by positivity
  have a3 : 0 ≤ (1 + q) ^ 2 * (q ^ 3 * (q ^ 3 - c)) := by positivity
  have a4 : 0 ≤ (1 + q) ^ 2 * (1 + q ^ 3) * q ^ 3 := by positivity
  refine fin_sq (Rs := q ^ 9 * (q + 2) ^ 2 + q ^ 6 + q ^ 5 + 2 * q ^ 3 * (q + 1) ^ 2 * (q ^ 3 + 1)
      + (2 * q + 1) ^ 2)
    ?_ ?_ (J_bound hh he₂ he₃ hu hu' hv hv' (by linarith) (by linarith : 1 + -b ≤ 1) (by linarith)
      (by linarith : 1 + -a ≤ 1)) ?_
  · have f1 : 0 ≤ (q ^ 2 + c) * (a + b) := by positivity
    have f0 : 0 ≤ q ^ 2 * (q ^ 3 - c) := by positivity
    have f2 : 0 ≤ q ^ 4 * (q ^ 2 - a) := by positivity
    have f2' : 0 ≤ a * (q ^ 4 - b) := by positivity
    have f3 : 0 ≤ (2 + q) ^ 2 * (q ^ 6 * (q ^ 3 - c)) := by positivity
    have f3' : 0 ≤ (2 + q) ^ 2 * (c * (q ^ 4 * (q ^ 2 - a))) := by positivity
    have f3'' : 0 ≤ (2 + q) ^ 2 * (c * (a * (q ^ 4 - b))) := by positivity
    rcases hσ with rfl | rfl <;> linarith
  · have f1 : 0 ≤ (q ^ 2 + c) * (q ^ 2 - a) := by positivity
    have f1' : 0 ≤ (q ^ 2 + c) * (q ^ 4 - b) := by positivity
    have f1'' : 0 ≤ (q ^ 2 + q ^ 4) * (q ^ 3 - c) := by positivity
    have f2 : 0 ≤ a * b := by positivity
    have f3 : 0 ≤ (2 + q) ^ 2 * (a * b * c) := by positivity
    have f4 : 0 ≤ q ^ 2 * c := by positivity
    have := T10_abs q h0 h1
    rcases hσ with rfl | rfl <;> linarith
  · refine le_trans (le_of_eq ?_) ((T10_le_limit q h0 h1).trans (le_of_eq (by unfold limF; ring)))
    subst hq; ring

/-- Determinant of a theta graph with `k`, `l`, `m` inner vertices. -/
noncomputable def thetaVal (x : ℝ) (k l m : ℕ) : ℂ :=
  ((x ^ 2 * (P x (k + 2) * P x (l + 2) * P x (m + 2))
        + 2 * x * (P x (k + 1) * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x (l + 1) * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x (m + 1))
        + 2 * (P x (k + 1) * P x (l + 1) * P x (m + 2) + P x (k + 1) * P x (l + 2) * P x (m + 1)
          + P x (k + 2) * P x (l + 1) * P x (m + 1))
        + (P x k * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x l * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x m) : ℝ) : ℂ)
      + 2 * ((-Complex.I) ^ (k + l) * P x (m + 2) + (-Complex.I) ^ (k + m) * P x (l + 2)
          + (-Complex.I) ^ (l + m) * P x (k + 2))

lemma thetaVal_swap (x : ℝ) (k l m : ℕ) : thetaVal x k l m = thetaVal x l k m := by
  unfold thetaVal
  rw [Nat.add_comm k l]
  push_cast
  ring

lemma thetaVal_swap' (x : ℝ) (k l m : ℕ) : thetaVal x k l m = thetaVal x k m l := by
  unfold thetaVal
  rw [Nat.add_comm l m]
  push_cast
  ring

/-- All cases of the theta inequality in the normalized variables. -/
lemma rows {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {k l m : ℕ} (hkl : k ≤ l) (hl : 1 ≤ l)
    (h1 : k % 2 = l % 2) (h2 : k % 2 ≠ m % 2) {σ e₂ e₃ : ℝ}
    (hσ : (σ = 1 ∧ (k + l) % 4 = 0) ∨ (σ = -1 ∧ (k + l) % 4 = 2))
    (he₂ : |e₂| = 1) (he₃ : |e₃| = 1) {a b c : ℝ} (ha : a = s ^ 2 * (-s ^ 2) ^ k)
    (hb : b = s ^ 2 * (-s ^ 2) ^ l) (hc : c = s ^ 2 * (-s ^ 2) ^ m) :
    ((1 + 2 * s ^ 2) ^ 2 + (s ^ 2) ^ 2 * (a + b + c) + (a * b + b * c + c * a)
      + (2 + s ^ 2) ^ 2 * (a * b * c) + 2 * σ * s ^ (k + l + 2) * (1 + s ^ 2) ^ 2 * (1 + c)) ^ 2
      + (2 * (1 + s ^ 2) ^ 2 * (e₂ * (s ^ (k + m + 2) * (1 + b)) + e₃ * (s ^ (l + m + 2) * (1 + a)))) ^ 2
      ≤ limF (s ^ 2) ^ 2 := by
  have h0' : 0 ≤ s ^ 2 := by positivity
  have h1' : s ^ 2 ≤ 1 := by nlinarith
  have hp : ∀ {i n : ℕ}, i ≤ n → s ^ n ≤ s ^ i := fun h => pow_le_pow_of_le_one hs.le hs1.le h
  have hp0 : ∀ n : ℕ, 0 ≤ s ^ n := fun n => pow_nonneg hs.le n
  have hσ' : σ = 1 ∨ σ = -1 := hσ.imp And.left And.left
  have ev : ∀ {n : ℕ}, n % 2 = 0 → s ^ 2 * (-s ^ 2) ^ n = s ^ (2 * n + 2) := by
    intro n hn
    rw [(Nat.even_iff.2 hn).neg_pow]; ring
  have od : ∀ {n : ℕ}, n % 2 = 1 → s ^ 2 * (-s ^ 2) ^ n = -s ^ (2 * n + 2) := by
    intro n hn
    rw [(Nat.odd_iff.2 hn).neg_pow]; ring
  have c2 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  have c3 : (s ^ 2) ^ 3 = s ^ 6 := by ring
  have c4 : (s ^ 2) ^ 4 = s ^ 8 := by ring
  have c5 : (s ^ 2) ^ 5 = s ^ 10 := by ring
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hl2 : l % 2 = 0 := by omega
    have hm : m % 2 = 1 := by omega
    rw [ev hk] at ha
    rw [ev hl2] at hb
    rw [od hm] at hc
    by_cases hk0 : k = 0
    · subst hk0
      by_cases hl3 : l = 2
      · subst hl3
        have hσ1 : σ = -1 := by rcases hσ with ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h]
        have := rowA (q := s ^ 2) (b := b) (g := s ^ (2 * m + 2)) (u := s ^ (0 + m + 2))
          (v := s ^ (2 + m + 2)) hs.le rfl h0' h1' (by rw [hb]; ring) (hp0 _)
          (by rw [c2]; exact hp (by omega)) he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
        refine le_trans (le_of_eq ?_) this
        rw [ha, hc, hσ1]; ring
      · by_cases hm1 : m = 1
        · subst hm1
          have := row2 (q := s ^ 2) (b := b) (w := s ^ (0 + l + 2)) (σ := σ) (u := s ^ (0 + 1 + 2))
            (v := s ^ (l + 1 + 2)) hs.le rfl h0' h1' (by rw [hb]; exact hp0 _)
            (by rw [hb, c5]; exact hp (by omega)) (hp0 _) (by rw [c3]; exact hp (by omega)) hσ'
            he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
          refine le_trans (le_of_eq ?_) this
          rw [ha, hc]; ring
        · have := row4 (q := s ^ 2) (b := b) (g := s ^ (2 * m + 2)) (w := s ^ (0 + l + 2)) (σ := σ)
            (u := s ^ (0 + m + 2)) (v := s ^ (l + m + 2)) hs.le rfl h0' h1' (by rw [hb]; exact hp0 _)
            (by rw [hb, c5]; exact hp (by omega)) (hp0 _) (by rw [c4]; exact hp (by omega))
            (hp0 _) (by rw [c3]; exact hp (by omega)) hσ'
            he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
          refine le_trans (le_of_eq ?_) this
          rw [ha, hc]; ring
    · have := row5 (q := s ^ 2) (a := a) (b := b) (g := s ^ (2 * m + 2)) (w := s ^ (k + l + 2))
        (σ := σ) (u := s ^ (k + m + 2)) (v := s ^ (l + m + 2)) hs.le rfl h0' h1'
        (by rw [ha]; exact hp0 _) (by rw [ha, c3]; exact hp (by omega))
        (by rw [hb]; exact hp0 _) (by rw [hb, c3]; exact hp (by omega)) (hp0 _)
        (by rw [c2]; exact hp (by omega)) (hp0 _) (by rw [c3]; exact hp (by omega)) hσ'
        he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
      refine le_trans (le_of_eq ?_) this
      rw [hc]; ring
  · have hl2 : l % 2 = 1 := by omega
    have hm : m % 2 = 0 := by omega
    rw [od hk] at ha
    rw [od hl2] at hb
    rw [ev hm] at hc
    by_cases hl1 : l = 1
    · have hk1 : k = 1 := by omega
      subst hl1; subst hk1
      have hσ1 : σ = -1 := by rcases hσ with ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h]
      have := rowB (q := s ^ 2) (c := c) (u := s ^ (1 + m + 2))
        (v := s ^ (1 + m + 2)) hs.le rfl h0' h1' (by rw [hc]; exact hp0 _)
        (by rw [hc]; exact hp (by omega)) he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
      refine le_trans (le_of_eq ?_) this
      rw [ha, hb, hσ1]; ring
    · by_cases hm0 : m = 0
      · subst hm0
        by_cases hk1 : k = 1
        · subst hk1
          have := row7 (q := s ^ 2) (b := s ^ (2 * l + 2)) (w := s ^ (1 + l + 2)) (σ := σ)
            (u := s ^ (1 + 0 + 2)) (v := s ^ (l + 0 + 2)) hs.le rfl h0' h1' (hp0 _)
            (by rw [c4]; exact hp (by omega)) (hp0 _) (by rw [c3]; exact hp (by omega)) hσ'
            he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
          refine le_trans (le_of_eq ?_) this
          rw [ha, hb, hc]; ring
        · have := row8 (q := s ^ 2) (a := s ^ (2 * k + 2)) (b := s ^ (2 * l + 2))
            (w := s ^ (k + l + 2)) (σ := σ)
            (u := s ^ (k + 0 + 2)) (v := s ^ (l + 0 + 2)) hs.le rfl h0' h1' (hp0 _)
            (by rw [c4]; exact hp (by omega)) (hp0 _) (by rw [c4]; exact hp (by omega)) (hp0 _)
            (by
              rcases hσ with ⟨h, h'⟩ | ⟨h, h'⟩
              · exact Or.inl ⟨h, by rw [c5]; exact hp (by omega)⟩
              · exact Or.inr ⟨h, by rw [c4]; exact hp (by omega)⟩)
            he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
          refine le_trans (le_of_eq ?_) this
          rw [ha, hb, hc]
      · have := row10 (q := s ^ 2) (a := s ^ (2 * k + 2)) (b := s ^ (2 * l + 2)) (c := c)
          (w := s ^ (k + l + 2)) (σ := σ)
          (u := s ^ (k + m + 2)) (v := s ^ (l + m + 2)) hs.le rfl h0' h1' (hp0 _)
          (by rw [c2]; exact hp (by omega)) (hp0 _) (by rw [c4]; exact hp (by omega))
          (by rw [hc]; exact hp0 _) (by rw [hc, c3]; exact hp (by omega)) (hp0 _)
          (by rw [c3]; exact hp (by omega)) hσ'
          he₂ he₃ (hp0 _) (hp (by omega)) (hp0 _) (hp (by omega))
        refine le_trans (le_of_eq ?_) this
        rw [ha, hb]

lemma theta_bound_aux {x s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2) {k l m : ℕ}
    (hkl : k ≤ l) (hl : 1 ≤ l) (h1 : k % 2 = l % 2) (h2 : k % 2 ≠ m % 2) :
    ‖thetaVal x k l m‖ * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2) := by
  obtain ⟨σ, hσ, hσI⟩ : ∃ σ : ℝ, ((σ = 1 ∧ (k + l) % 4 = 0) ∨ (σ = -1 ∧ (k + l) % 4 = 2)) ∧
      (-Complex.I) ^ (k + l) = σ := by
    rcases (by omega : (k + l) % 4 = 0 ∨ (k + l) % 4 = 2) with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩, by rw [I_pow_zero h]; simp⟩
    · exact ⟨-1, Or.inr ⟨rfl, h⟩, by rw [I_pow_two h]; simp⟩
  obtain ⟨e₂, he₂, hI₂⟩ := I_pow_odd (k := k + m) (by omega)
  obtain ⟨e₃, he₃, hI₃⟩ := I_pow_odd (k := l + m) (by omega)
  have A1 := P_closed2 hx k
  obtain ⟨A0, Am⟩ := P_closed hx k
  have B1 := P_closed2 hx l
  obtain ⟨B0, Bm⟩ := P_closed hx l
  have C1 := P_closed2 hx m
  obtain ⟨C0, Cm⟩ := P_closed hx m
  have key := rows hs hs1 hkl hl h1 h2 hσ (abs_of_sq_one _ he₂) (abs_of_sq_one _ he₃) rfl rfl rfl
  set R := x ^ 2 * (P x (k + 2) * P x (l + 2) * P x (m + 2))
        + 2 * x * (P x (k + 1) * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x (l + 1) * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x (m + 1))
        + 2 * (P x (k + 1) * P x (l + 1) * P x (m + 2) + P x (k + 1) * P x (l + 2) * P x (m + 1)
          + P x (k + 2) * P x (l + 1) * P x (m + 1))
        + (P x k * P x (l + 2) * P x (m + 2) + P x (k + 2) * P x l * P x (m + 2)
          + P x (k + 2) * P x (l + 2) * P x m) with hRdef
  have hz : thetaVal x k l m = ((R + 2 * σ * P x (m + 2) : ℝ) : ℂ)
      + ((2 * (e₂ * P x (l + 2) + e₃ * P x (k + 2)) : ℝ) : ℂ) * Complex.I := by
    rw [thetaVal, ← hRdef, hσI, hI₂, hI₃]; push_cast; ring
  have hR : (R + 2 * σ * P x (m + 2)) * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3
      = (1 + 2 * s ^ 2) ^ 2 + (s ^ 2) ^ 2 * (s ^ 2 * (-s ^ 2) ^ k + s ^ 2 * (-s ^ 2) ^ l
          + s ^ 2 * (-s ^ 2) ^ m)
        + (s ^ 2 * (-s ^ 2) ^ k * (s ^ 2 * (-s ^ 2) ^ l) + s ^ 2 * (-s ^ 2) ^ l * (s ^ 2 * (-s ^ 2) ^ m)
          + s ^ 2 * (-s ^ 2) ^ m * (s ^ 2 * (-s ^ 2) ^ k))
        + (2 + s ^ 2) ^ 2 * (s ^ 2 * (-s ^ 2) ^ k * (s ^ 2 * (-s ^ 2) ^ l) * (s ^ 2 * (-s ^ 2) ^ m))
        + 2 * σ * s ^ (k + l + 2) * (1 + s ^ 2) ^ 2 * (1 + s ^ 2 * (-s ^ 2) ^ m) := by
    calc (R + 2 * σ * P x (m + 2)) * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3
        = (x * s) ^ 2 * ((P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2)))
          + 2 * (x * s) * s * ((P x (k + 1) * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2))
            + (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x (l + 1) * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2))
            + (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x (m + 1) * s ^ m * (1 + s ^ 2)))
          + 2 * s ^ 2 * ((P x (k + 1) * s ^ k * (1 + s ^ 2)) * (P x (l + 1) * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2))
            + (P x (k + 1) * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x (m + 1) * s ^ m * (1 + s ^ 2))
            + (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x (l + 1) * s ^ l * (1 + s ^ 2))
              * (P x (m + 1) * s ^ m * (1 + s ^ 2)))
          + s ^ 2 * ((P x k * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2))
            + (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x l * s ^ l * (1 + s ^ 2))
              * (P x (m + 2) * s ^ m * (1 + s ^ 2))
            + (P x (k + 2) * s ^ k * (1 + s ^ 2)) * (P x (l + 2) * s ^ l * (1 + s ^ 2))
              * (P x m * s ^ m * (1 + s ^ 2)))
          + 2 * σ * s ^ (k + l + 2) * (1 + s ^ 2) ^ 2 * (P x (m + 2) * s ^ m * (1 + s ^ 2)) := by
          rw [hRdef]; ring
      _ = _ := by rw [hx, A1, A0, Am, B1, B0, Bm, C1, C0, Cm]; ring
  have hJ : (2 * (e₂ * P x (l + 2) + e₃ * P x (k + 2))) * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3
      = 2 * (1 + s ^ 2) ^ 2 * (e₂ * (s ^ (k + m + 2) * (1 + s ^ 2 * (-s ^ 2) ^ l))
        + e₃ * (s ^ (l + m + 2) * (1 + s ^ 2 * (-s ^ 2) ^ k))) := by
    rw [← A1, ← B1]; ring
  have hsq : (‖thetaVal x k l m‖ * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3) ^ 2 ≤ limF (s ^ 2) ^ 2 := by
    calc _ = ((R + 2 * σ * P x (m + 2)) * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3) ^ 2
          + ((2 * (e₂ * P x (l + 2) + e₃ * P x (k + 2))) * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3) ^ 2 := by
          rw [mul_pow, mul_pow, hz, norm_sq_add]; ring
      _ ≤ _ := by rw [hR, hJ]; exact key
  exact le_of_sq_le_sq hsq (by unfold limF; positivity)

/-- Theta graphs with an odd cycle. -/
lemma theta_bound {x s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2) {k l m : ℕ}
    (hkl : ¬ (k = 0 ∧ l = 0)) (hkm : ¬ (k = 0 ∧ m = 0)) (hlm : ¬ (l = 0 ∧ m = 0))
    (hpar : ¬ (k % 2 = l % 2 ∧ k % 2 = m % 2)) :
    ‖thetaVal x k l m‖ * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2) := by
  have two : ∀ {k l m : ℕ}, ¬ (k = 0 ∧ l = 0) → k % 2 = l % 2 → k % 2 ≠ m % 2 →
      ‖thetaVal x k l m‖ * s ^ (k + l + m + 2) * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2) := by
    intro k l m h h1 h2
    rcases le_total k l with h3 | h3
    · exact theta_bound_aux hs hs1 hx h3 (by omega) h1 h2
    · rw [thetaVal_swap, Nat.add_comm k l]
      exact theta_bound_aux hs hs1 hx h3 (by omega) h1.symm (by omega)
  rcases (by omega : (k % 2 = l % 2 ∧ k % 2 ≠ m % 2) ∨ (k % 2 = m % 2 ∧ k % 2 ≠ l % 2) ∨
      (l % 2 = m % 2 ∧ l % 2 ≠ k % 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact two hkl h1 h2
  · rw [thetaVal_swap', show k + l + m + 2 = k + m + l + 2 by ring]
    exact two hkm h1 h2
  · rw [thetaVal_swap, thetaVal_swap', show k + l + m + 2 = l + m + k + 2 by ring]
    exact two hlm h1 h2

/-! ### Finding the cycles and paths -/

omit [Fintype V] in
lemma Tail.interior {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) :
    (k ≠ 0 → 1 ≤ deg G S a) ∧ ∀ w ∈ S, w ∉ K → w ≠ a → 2 ≤ deg G S w := by
  induction h with
  | nil h => exact ⟨fun h => absurd rfl h, fun w hw hw' => absurd hw hw'⟩
  | @cons S b k a h ha hab hu ih =>
    have hsub : S ⊆ insert a S := Finset.subset_insert _ _
    refine ⟨fun _ => deg_pos (hsub h.a_mem) hab, fun w hw hwK hwa => ?_⟩
    have hwS := (Finset.mem_insert.1 hw).resolve_left hwa
    by_cases hwb : w = b
    · subst hwb
      have hk : k ≠ 0 := by
        rintro rfl
        obtain ⟨h1, h2⟩ := h.zero
        exact hwK (h1 ▸ h.v_mem)
      have h1 := ih.1 hk
      have h2 := deg_erase (G := G) (F := insert a S) (Finset.mem_insert_self a S) hab.symm
      rw [Finset.erase_insert ha] at h2
      omega
    · exact (ih.2 w hwS hwK hwb).trans (deg_mono hsub w)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Tail.no_adj {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) :
    ∀ i ∈ S, i ∉ K → ∀ j ∈ K, G.Adj i j → j = v := by
  induction h with
  | nil h => exact fun i hi hi' => absurd hi hi'
  | @cons S b k a h ha hab hu ih =>
    intro i hi hiK j hj hadj
    rcases Finset.mem_insert.1 hi with hia | hi
    · rw [hia] at hadj
      have hjb := hu j (h.sub hj) hadj
      by_cases hk : k = 0
      · subst hk; rw [hjb, h.zero.1]
      · exact absurd (hjb ▸ hj) (h.a_notMem hk)
    · exact ih i hi hiK j hj hadj

omit [Fintype V] in
lemma Tail.deg_v {K S : Finset V} {v a : V} {k : ℕ} (h : Tail G K v S a k) :
    deg G S v = deg G K v + (if k = 0 then 0 else 1) := by
  induction h with
  | nil h => simp
  | @cons S b k a h ha hab hu ih =>
    have hvS : v ∈ S := h.sub h.v_mem
    have e : (insert a S).erase a = S := Finset.erase_insert ha
    by_cases hk : k = 0
    · subst hk
      obtain ⟨h1, h2⟩ := h.zero
      have h3 := deg_erase (G := G) (F := insert a S) (Finset.mem_insert_self a S)
        (w := v) (h1 ▸ hab.symm)
      rw [e] at h3
      simp only [if_true, add_zero] at ih
      simp only [Nat.succ_ne_zero, if_false]
      omega
    · have hva : ¬ G.Adj v a := by
        intro hadj
        have := hu v hvS hadj.symm
        exact h.a_notMem hk (this ▸ h.v_mem)
      have h3 := deg_erase' (G := G) (F := insert a S) hva
      rw [e] at h3
      rw [if_neg hk] at ih
      simp only [Nat.succ_ne_zero, if_false]
      omega

omit [Fintype V] [DecidableEq V] in
lemma deg_eq_of_closed {C T : Finset V} (hCT : C ⊆ T) {w : V}
    (h : ∀ j ∈ T, j ∉ C → ¬ G.Adj w j) : deg G C w = deg G T w := by
  unfold deg
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hCT h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by_contra fun h3 => h j h1 h3 h2, h2⟩⟩

/-- A cycle through `u`: a path `Q` from `a` to `z` whose ends are the neighbours of `u`. -/
structure Loop (G : SimpleGraph V) (u a z : V) (Q : Finset V) (k : ℕ) : Prop where
  tail : Tail G {z} z Q a k
  hu : u ∉ Q
  haz : a ≠ z
  hN : ∀ w ∈ Q, G.Adj u w ↔ w = a ∨ w = z

omit [Fintype V] [DecidableRel G.Adj] in
lemma Loop.z_mem {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k) : z ∈ Q :=
  h.tail.sub (Finset.mem_singleton_self z)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Loop.pos {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd h.tail.zero.1 h.haz
  · exact hk

omit [Fintype V] [DecidableRel G.Adj] in
lemma Loop.card {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k) :
    (insert u Q).card = k + 2 := by
  rw [Finset.card_insert_of_notMem h.hu, h.tail.card, Finset.card_singleton]; ring

lemma Loop.det {x : ℝ} (hx : 0 < x) {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k) :
    D G x (insert u Q) = cyc x k ∧ D G x Q = P x (k + 3) := by
  refine ⟨cycle_det hx h.tail h.hu h.haz h.hN, ?_⟩
  rw [(h.tail.det hx).1, D_single, Finset.erase_singleton, D_empty, P_step x (k + 1)]
  push_cast; ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma Loop.color {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k) (hk : k % 2 = 0) :
    ∃ χ, Proper G χ (insert u Q) := by
  obtain ⟨χ, h1, h2, h3⟩ := h.tail.color (fun _ => true) (by
    intro i hi j hj hadj
    rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj] at hadj
    exact absurd hadj (G.loopless.irrefl _))
  rw [if_pos (Nat.even_iff.2 hk)] at h3
  refine ⟨_, h2.insert h.hu false ?_⟩
  intro i hi hadj
  rcases (h.hN i hi).1 hadj with rfl | rfl
  · simpa using h3
  · simpa using h1 _ (Finset.mem_singleton_self _)

omit [Fintype V] in
/-- If the cycle has no other neighbours in `T` except at `u`, it is two-regular. -/
lemma Loop.reg {T : Finset V} {u a z : V} {Q : Finset V} {k : ℕ} (h : Loop G u a z Q k)
    (hT : insert u Q ⊆ T) (hdeg : ∀ w ∈ Q, deg G T w = 2)
    (hno : ∀ i ∈ Q, ∀ j ∈ T, j ∉ insert u Q → ¬ G.Adj i j) :
    ∀ w ∈ insert u Q, deg G (insert u Q) w = 2 := by
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | hw
  · unfold deg
    rw [Finset.card_eq_two]
    refine ⟨a, z, h.haz, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · rw [h1] at h2; exact absurd h2 (G.loopless.irrefl _)
      · exact (h.hN j h1).1 h2
    · rintro (rfl | rfl)
      · exact ⟨Or.inr h.tail.a_mem, (h.hN _ h.tail.a_mem).2 (Or.inl rfl)⟩
      · exact ⟨Or.inr h.z_mem, (h.hN _ h.z_mem).2 (Or.inr rfl)⟩
  · rw [deg_eq_of_closed hT (hno w hw)]
    exact hdeg w hw

omit [Fintype V] in
lemma W_reg {C : Finset V} (h : ∀ w ∈ C, deg G C w = 2) : W G C = 2 * C.card := by
  unfold W
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] in
/-- In a two-regular set, the cycle through `v`. -/
lemma two_reg {K : Finset V} (hK : ∀ w ∈ K, deg G K w = 2) {v : V} (hv : v ∈ K) :
    ∃ a z Q k, insert v Q ⊆ K ∧ Loop G v a z Q k ∧
      ∀ i ∈ insert v Q, ∀ j ∈ K, j ∉ insert v Q → ¬ G.Adj i j := by
  obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.1 (hK v hv)
  have mN : ∀ w, (w ∈ K ∧ G.Adj v w) ↔ (w = a ∨ w = b) := by
    intro w
    rw [← Finset.mem_filter, hN]; simp
  have ha := (mN a).2 (Or.inl rfl)
  have haF : a ∈ K.erase v := Finset.mem_erase.2 ⟨ha.2.ne', ha.1⟩
  have hda : deg G (K.erase v) a = 1 := by
    have := deg_erase hv ha.2.symm
    rw [hK a ha.1] at this; omega
  rcases trace v (K.erase v) a haF (fun w hw _ =>
      (deg_mono (Finset.erase_subset _ _) w).trans (hK w (Finset.mem_of_mem_erase hw)).le)
      (Or.inr hda.le) with ⟨K', k, hT⟩ | ⟨z, Q, k, hQ, hvQ, hT, hno, hz, hz0⟩
  · exact absurd (hT.sub hT.v_mem) (Finset.notMem_erase v K)
  · have hzQ : z ∈ Q := hT.sub (Finset.mem_singleton_self z)
    have hzK : z ∈ K := Finset.mem_of_mem_erase (hQ hzQ)
    have hzv : G.Adj z v := by
      by_contra hcon
      have := deg_erase' (F := K) hcon
      rw [hK z hzK] at this; omega
    have haz : a ≠ z := by
      rintro rfl
      by_cases hk : k = 0
      · have := hz0 hk; omega
      · exact hT.a_notMem hk (Finset.mem_singleton_self _)
    have hzb : z = b := ((mN z).1 ⟨hzK, hzv.symm⟩).resolve_left haz.symm
    refine ⟨a, z, Q, k, ?_, ⟨hT, hvQ, haz, ?_⟩, ?_⟩
    · exact Finset.insert_subset hv (hQ.trans (Finset.erase_subset _ _))
    · intro w hw
      rw [hzb, ← mN w]
      exact ⟨fun h => ⟨Finset.mem_of_mem_erase (hQ hw), h⟩, fun h => h.2⟩
    · intro i hi j hj hjC hadj
      have hjv : j ≠ v := by rintro rfl; exact hjC (Finset.mem_insert_self _ _)
      have hjQ : j ∉ Q := fun h => hjC (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rcases (mN j).1 ⟨hj, hadj⟩ with rfl | rfl
        · exact hjQ hT.a_mem
        · exact hjQ (hzb ▸ hzQ)
      · exact hno i hi j (Finset.mem_erase.2 ⟨hjv, hj⟩) hjQ hadj

omit [Fintype V] in
lemma sdiff_reg {K C : Finset V} (hK : ∀ w ∈ K, deg G K w = 2)
    (hno : ∀ i ∈ C, ∀ j ∈ K, j ∉ C → ¬ G.Adj i j) (hCK : C ⊆ K) :
    ∀ w ∈ K \ C, deg G (K \ C) w = 2 := by
  intro w hw
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
  rw [deg_eq_of_closed Finset.sdiff_subset, hK w h1]
  intro j hj hj' hadj
  have hjC : j ∈ C := by
    by_contra h; exact hj' (Finset.mem_sdiff.2 ⟨hj, h⟩)
  exact hno j hjC w h1 h2 hadj.symm

/-! ### The bound on every core -/

/-- What we know about the whole graph. -/
structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  conn : Conn G Finset.univ
  edges : W G Finset.univ = 2 * Fintype.card V + 2
  nocol : ∀ χ, ¬ Proper G χ Finset.univ
  noeven : ∀ {C₁ C₂ : Finset V} {χ : V → Bool}, W G C₁ = 2 * C₁.card → C₁.Nonempty →
    Proper G χ C₁ → (∀ w ∈ C₂, deg G C₂ w = 2) → C₂.Nonempty →
    (∀ p ∈ C₁, ∀ q ∈ C₁, p ∈ C₂ → q ∈ C₂ → p = q) → False

/-- The bound to be proved for a vertex set. -/
def Good (G : SimpleGraph V) [DecidableRel G.Adj] (x s : ℝ) (T : Finset V) : Prop :=
  ‖D G x T‖ * s ^ T.card * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2)

lemma small_limF {s A : ℝ} (hs : 0 < s) (hs1 : s < 1) (h : A ≤ (1 + (s ^ 2) ^ 3) ^ 2) :
    A * (1 + s ^ 2) ^ 3 ≤ limF (s ^ 2) := by
  have hq0 : 0 ≤ s ^ 2 := by positivity
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  calc A * (1 + s ^ 2) ^ 3 ≤ (1 + (s ^ 2) ^ 3) ^ 2 * (1 + s ^ 2) ^ 3 := by gcongr
    _ = (s ^ 2 + 1) ^ 3 * ((s ^ 2) ^ 3 + 1) ^ 2 := by ring
    _ ≤ (s ^ 2 + 1) * ((s ^ 2) ^ 3 + 1) ^ 2 * ((s ^ 2) ^ 2 + 3 * s ^ 2 + 1) :=
        uni_le_dumbbell (s ^ 2) hq0 hq1
    _ ≤ limF (s ^ 2) := dumbbell_le_limit (s ^ 2) hq0 hq1

/-- Two cycles meeting in at most one vertex are both odd. -/
lemma Setup.odd (hG : Setup G) {u a z v b y : V} {Q R : Finset V} {k l : ℕ}
    (h1 : Loop G u a z Q k) (r1 : ∀ w ∈ insert u Q, deg G (insert u Q) w = 2)
    (h2 : Loop G v b y R l) (r2 : ∀ w ∈ insert v R, deg G (insert v R) w = 2)
    (hcap : ∀ p ∈ insert u Q, ∀ q ∈ insert u Q, p ∈ insert v R → q ∈ insert v R → p = q) :
    k % 2 = 1 ∧ l % 2 = 1 := by
  constructor
  · by_contra h
    obtain ⟨χ, hχ⟩ := h1.color (by omega)
    exact hG.noeven (W_reg r1) (Finset.insert_nonempty _ _) hχ r2 (Finset.insert_nonempty _ _) hcap
  · by_contra h
    obtain ⟨χ, hχ⟩ := h2.color (by omega)
    exact hG.noeven (W_reg r2) (Finset.insert_nonempty _ _) hχ r1 (Finset.insert_nonempty _ _)
      (fun p hp q hq hp' hq' => hcap p hp' q hq' hp hq)

/-- Two-regular sets: one cycle, or two odd cycles. -/
lemma good_reg (hG : Setup G) {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1)
    (hx : x * s = 1 - s ^ 2) {T : Finset V} (hT : ∀ w ∈ T, deg G T w = 2) (hne : T.Nonempty) :
    Good G x s T := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨a, z, Q, k, hQ, hL, hno⟩ := two_reg hT hu
  have r1 := hL.reg hQ (fun w hw => hT w (hQ (Finset.mem_insert_of_mem hw)))
    (fun i hi => hno i (Finset.mem_insert_of_mem hi))
  have r2 := sdiff_reg hT hno hQ
  have hTe : insert u Q ∪ (T \ insert u Q) = T := Finset.union_sdiff_of_subset hQ
  have hdis : Disjoint (insert u Q) (T \ insert u Q) := Finset.disjoint_sdiff
  unfold Good
  by_cases hR : T \ insert u Q = ∅
  · have hT' : T = insert u Q := by rw [← hTe, hR, Finset.union_empty]
    rw [hT', (hL.det hx0).1, hL.card]
    exact small_limF hs hs1 (cyc_norm hs hs1 hx hL.pos)
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hR
    obtain ⟨b, y, R, l, hR', hL2, hno2⟩ := two_reg r2 hv
    have r3 := hL2.reg hR' (fun w hw => r2 w (hR' (Finset.mem_insert_of_mem hw)))
      (fun i hi => hno2 i (Finset.mem_insert_of_mem hi))
    have r4 := sdiff_reg r2 hno2 hR'
    have hrest : (T \ insert u Q) \ insert v R = ∅ := by
      by_contra h
      have h3 := excess_three hG.conn hG.edges.le (insert u Q) (insert v R)
        ((T \ insert u Q) \ insert v R) (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
        (Finset.nonempty_iff_ne_empty.2 h) (hdis.mono_right hR')
        (hdis.mono_right Finset.sdiff_subset) Finset.disjoint_sdiff
      rw [W_reg r1, W_reg r3, W_reg r4] at h3
      omega
    have hR2 : T \ insert u Q = insert v R := by
      rw [← Finset.union_sdiff_of_subset hR', hrest, Finset.union_empty]
    have hdis2 : Disjoint (insert u Q) (insert v R) := hdis.mono_right hR'
    obtain ⟨hk, hl⟩ := hG.odd hL r1 hL2 r3
      (fun p hp _ _ hp' _ => absurd hp' (Finset.disjoint_left.1 hdis2 hp))
    rw [← hTe, D_union G x _ _ hdis (fun i hi j hj => hno i hi j (Finset.mem_sdiff.1 hj).1
      (Finset.mem_sdiff.1 hj).2), Finset.card_union_of_disjoint hdis, hR2, (hL.det hx0).1,
      (hL2.det hx0).1, hL.card, hL2.card, norm_mul]
    apply small_limF hs hs1
    have hq0 : 0 ≤ s ^ 2 := by positivity
    have hq1 : s ^ 2 ≤ 1 := by nlinarith
    have e1 : (s ^ 2) ^ (k + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
    have e2 : (s ^ 2) ^ (l + 2) ≤ (s ^ 2) ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by omega)
    calc ‖cyc x k‖ * ‖cyc x l‖ * s ^ (k + 2 + (l + 2))
        = (‖cyc x k‖ * s ^ (k + 2)) * (‖cyc x l‖ * s ^ (l + 2)) := by ring
      _ = (1 + (s ^ 2) ^ (k + 2)) * (1 + (s ^ 2) ^ (l + 2)) := by
          rw [cyc_odd_norm hs hx hk, cyc_odd_norm hs hx hl]
      _ ≤ (1 + (s ^ 2) ^ 3) * (1 + (s ^ 2) ^ 3) := by gcongr
      _ = _ := by ring

/-! ### Cores with branch vertices -/

omit [Fintype V] in
/-- A path from a neighbour of `u` that ends without meeting `v` closes up to a cycle at `u`. -/
lemma close_loop {T R Q : Finset V} {u a v z : V} {k : ℕ} (hu : u ∈ T) (hR : R ⊆ T.erase u)
    (hcl : ∀ i ∈ R, ∀ j ∈ T.erase u, j ∉ R → i ≠ v → ¬ G.Adj i j)
    (hdeg : ∀ w ∈ T.erase u, w ≠ v → deg G T w = 2) (hua : G.Adj u a)
    (hQ : Q ⊆ R) (hvQ : v ∉ Q) (hT : Tail G {z} z Q a k)
    (hno : ∀ i ∈ Q, ∀ j ∈ R, j ∉ Q → ¬ G.Adj i j) (hz : deg G R z ≤ 1)
    (hz0 : k = 0 → deg G R z = 0) :
    Loop G u a z Q k ∧ G.Adj u z ∧ ∀ i ∈ Q, ∀ j ∈ T, j ∉ insert u Q → ¬ G.Adj i j := by
  have hiv : ∀ i ∈ Q, i ≠ v := by rintro i hi rfl; exact hvQ hi
  have hzQ : z ∈ Q := hT.sub (Finset.mem_singleton_self z)
  have hRF : ∀ i ∈ Q, deg G R i = deg G (T.erase u) i := fun i hi =>
    deg_eq_of_closed hR (fun j hj hj' => hcl i (hQ hi) j hj hj' (hiv i hi))
  have hd2 : ∀ i ∈ Q, deg G T i = 2 := fun i hi => hdeg i (hR (hQ hi)) (hiv i hi)
  have hzu : G.Adj z u := by
    by_contra hcon
    have h1 := deg_erase' (F := T) hcon
    rw [← hRF z hzQ, hd2 z hzQ] at h1
    omega
  have hda : deg G R a = 1 := by
    have h1 := deg_erase hu hua.symm
    rw [← hRF a hT.a_mem, hd2 a hT.a_mem] at h1
    omega
  have haz : a ≠ z := by
    rintro rfl
    by_cases hk : k = 0
    · have := hz0 hk; omega
    · exact hT.a_notMem hk (Finset.mem_singleton_self _)
  refine ⟨⟨hT, fun h => Finset.notMem_erase u T (hR (hQ h)), haz, ?_⟩, hzu.symm, ?_⟩
  · intro w hw
    constructor
    · intro h
      by_contra hcon
      rw [not_or] at hcon
      have h1 := hT.interior.2 w hw (by simpa using hcon.2) hcon.1
      have h2 := deg_erase hu h.symm
      rw [← hRF w hw, hd2 w hw] at h2
      have h3 := deg_mono (G := G) hQ w
      omega
    · rintro (rfl | rfl)
      · exact hua
      · exact hzu.symm
  · intro i hi j hj hjQ hadj
    have hju : j ≠ u := by rintro rfl; exact hjQ (Finset.mem_insert_self _ _)
    have hjQ' : j ∉ Q := fun h => hjQ (Finset.mem_insert_of_mem h)
    have hjF : j ∈ T.erase u := Finset.mem_erase.2 ⟨hju, hj⟩
    by_cases hjR : j ∈ R
    · exact hno i hi j hjR hjQ' hadj
    · exact hcl i (hQ hi) j hjF hjR (hiv i hi) hadj

/-- A two-regular part with no edges to the rest cannot sit next to a set with three
independent cycles' worth of edges. -/
lemma no_rest (hG : Setup G) {T R : Finset V} (hRT : R ⊆ T) (hW : W G T = 2 * T.card + 2)
    (hR : ∀ w ∈ R, deg G R w = 2) (hno : ∀ i ∈ R, ∀ j ∈ T, j ∉ R → ¬ G.Adj i j) {u : V}
    (hu : u ∈ T) (huR : u ∉ R) : R = ∅ := by
  by_contra h
  have hd : Disjoint (T \ R) R := Finset.sdiff_disjoint
  have h1 := excess_two hG.conn hG.edges.le (T \ R) R ⟨u, Finset.mem_sdiff.2 ⟨hu, huR⟩⟩
    (Finset.nonempty_iff_ne_empty.2 h) hd
  have h2 := W_union (G := G) hd
  have h3 : ∑ j ∈ R, deg G (T \ R) j = 0 := by
    refine Finset.sum_eq_zero fun j hj => deg_eq_zero fun i hi => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hi
    exact hno j hj i h4 h5
  have h4 := Finset.card_union_of_disjoint hd
  rw [Finset.sdiff_union_of_subset hRT] at h2 h4
  omega

lemma good_four (hG : Setup G) {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1)
    (hx : x * s = 1 - s ^ 2) {T : Finset V} {u : V} (hu : u ∈ T) (hdu : deg G T u = 4)
    (hdeg : ∀ w ∈ T.erase u, deg G T w = 2) : Good G x s T := by
  have huF : u ∉ T.erase u := Finset.notMem_erase u T
  have hW : W G T = 2 * T.card + 2 := by
    unfold W
    rw [← Finset.add_sum_erase _ _ hu, hdu, Finset.sum_congr rfl hdeg, Finset.sum_const,
      Finset.card_erase_of_mem hu]
    have : 0 < T.card := Finset.card_pos.2 ⟨u, hu⟩
    simp only [smul_eq_mul]; omega
  have hNsub : ∀ S : Finset V, (∀ w ∈ S, w ∈ T ∧ G.Adj u w) → S.card ≤ 4 := by
    intro S hS
    rw [← hdu]
    exact Finset.card_le_card fun w hw => Finset.mem_filter.2 (hS w hw)
  have hdegF : ∀ w ∈ T.erase u, w ≠ u → deg G T w = 2 := fun w hw _ => hdeg w hw
  have hle2 : ∀ R ⊆ T.erase u, ∀ w ∈ R, w ≠ u → deg G R w ≤ 2 := fun R hR w hw _ =>
    (deg_mono (hR.trans (Finset.erase_subset _ _)) w).trans (hdeg w (hR hw)).le
  have hle1 : ∀ R ⊆ T.erase u, ∀ w ∈ R, G.Adj u w → deg G R w ≤ 1 := by
    intro R hR w hw h
    have h1 := deg_erase hu h.symm
    rw [hdeg w (hR hw)] at h1
    exact (deg_mono hR w).trans (by omega)
  obtain ⟨a, ha⟩ : (T.filter (G.Adj u)).Nonempty :=
    Finset.card_pos.1 (by unfold deg at hdu; omega)
  obtain ⟨haT, hua⟩ := Finset.mem_filter.1 ha
  have haF : a ∈ T.erase u := Finset.mem_erase.2 ⟨hua.ne', haT⟩
  rcases trace u (T.erase u) a haF (hle2 _ subset_rfl) (Or.inr (hle1 _ subset_rfl a haF hua)) with
    ⟨K, k, hT⟩ | ⟨z, Q, k, hQ, huQ, hT, hno, hz, hz0⟩
  · exact absurd (hT.sub hT.v_mem) huF
  obtain ⟨L1, huz, no1⟩ := close_loop hu subset_rfl (fun i _ j hj hj' => absurd hj hj') hdegF hua
    hQ huQ hT hno hz hz0
  -- a third neighbour, off the first cycle
  obtain ⟨b, hb, hbQ⟩ : ∃ b ∈ T.filter (G.Adj u), b ∉ Q := by
    by_contra hcon
    push Not at hcon
    have h1 : T.filter (G.Adj u) ⊆ {a, z} := by
      intro w hw
      simpa using (L1.hN w (hcon w hw)).1 (Finset.mem_filter.1 hw).2
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    unfold deg at hdu; omega
  obtain ⟨hbT, hub⟩ := Finset.mem_filter.1 hb
  have hbF : b ∈ T.erase u := Finset.mem_erase.2 ⟨hub.ne', hbT⟩
  have hRF : T.erase u \ Q ⊆ T.erase u := Finset.sdiff_subset
  have hbR : b ∈ T.erase u \ Q := Finset.mem_sdiff.2 ⟨hbF, hbQ⟩
  have hcl : ∀ i ∈ T.erase u \ Q, ∀ j ∈ T.erase u, j ∉ T.erase u \ Q → i ≠ u → ¬ G.Adj i j := by
    intro i hi j hj hj' hiu hadj
    have hjQ : j ∈ Q := by by_contra h; exact hj' (Finset.mem_sdiff.2 ⟨hj, h⟩)
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    exact no1 j hjQ i (Finset.mem_of_mem_erase h1) (by simp [hiu, h2]) hadj.symm
  rcases trace u (T.erase u \ Q) b hbR (hle2 _ hRF) (Or.inr (hle1 _ hRF b hbR hub)) with
    ⟨K, l, hT2⟩ | ⟨y, R, l, hR, huR, hT2, hno2, hy, hy0⟩
  · exact absurd (hRF (hT2.sub hT2.v_mem)) huF
  obtain ⟨L2, huy, no2⟩ := close_loop hu hRF hcl hdegF hub hR huR hT2 hno2 hy hy0
  have hQF : ∀ w ∈ Q, w ∈ T.erase u := fun w hw => hQ hw
  have hRF' : ∀ w ∈ R, w ∈ T.erase u ∧ w ∉ Q := fun w hw => Finset.mem_sdiff.1 (hR hw)
  have hdQR : Disjoint Q R := Finset.disjoint_right.2 fun w hw => (hRF' w hw).2
  have hrest : (T.erase u \ Q) \ R = ∅ := by
    have key : ∀ w ∈ (T.erase u \ Q) \ R, ∀ j ∈ T, j ∉ (T.erase u \ Q) \ R → ¬ G.Adj w j := by
      intro w hw j hj hj' hadj
      obtain ⟨h1, hwR⟩ := Finset.mem_sdiff.1 hw
      obtain ⟨hwF, hwQ⟩ := Finset.mem_sdiff.1 h1
      have hwT := Finset.mem_of_mem_erase hwF
      have hwu := (Finset.mem_erase.1 hwF).1
      by_cases hju : j = u
      · rw [hju] at hadj
        have h2 := hNsub {a, z, b, y, w} (by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact ⟨haT, hua⟩
          · exact ⟨Finset.mem_of_mem_erase (hQF _ L1.z_mem), huz⟩
          · exact ⟨hbT, hub⟩
          · exact ⟨Finset.mem_of_mem_erase (hRF' _ L2.z_mem).1, huy⟩
          · exact ⟨hwT, hadj.symm⟩)
        have hyQ := (hRF' _ L2.z_mem).2
        have n1 : a ≠ b := by rintro rfl; exact hbQ L1.tail.a_mem
        have n2 : a ≠ y := by rintro rfl; exact hyQ L1.tail.a_mem
        have n3 : a ≠ w := by rintro rfl; exact hwQ L1.tail.a_mem
        have n4 : z ≠ b := by rintro rfl; exact hbQ L1.z_mem
        have n5 : z ≠ y := by rintro rfl; exact hyQ L1.z_mem
        have n6 : z ≠ w := by rintro rfl; exact hwQ L1.z_mem
        have n7 : b ≠ w := by rintro rfl; exact hwR L2.tail.a_mem
        have n8 : y ≠ w := by rintro rfl; exact hwR L2.z_mem
        rw [Finset.card_insert_of_notMem (by simp [L1.haz, n1, n2, n3]),
          Finset.card_insert_of_notMem (by simp [n4, n5, n6]),
          Finset.card_insert_of_notMem (by simp [L2.haz, n7]),
          Finset.card_insert_of_notMem (by simp [n8]), Finset.card_singleton] at h2
        omega
      · by_cases hjQ : j ∈ Q
        · exact no1 j hjQ w hwT (by simp [hwu, hwQ]) hadj.symm
        · by_cases hjR : j ∈ R
          · exact no2 j hjR w hwT (by simp [hwu, hwR]) hadj.symm
          · exact hj' (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hju, hj⟩, hjQ⟩, hjR⟩)
    have hsub : (T.erase u \ Q) \ R ⊆ T := fun w hw =>
      Finset.mem_of_mem_erase (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hw).1).1
    refine no_rest hG hsub hW (fun w hw => ?_) key hu (fun h => huF
      (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).1)
    rw [deg_eq_of_closed hsub (key w hw)]
    exact hdeg w (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hw).1).1
  have hR' : T.erase u \ Q = R :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hrest) hR
  have hTe : T = insert u (Q ∪ R) := by
    rw [← hR', Finset.union_sdiff_of_subset hQ, Finset.insert_erase hu]
  have hsub1 : insert u Q ⊆ T := Finset.insert_subset hu (fun w hw => Finset.mem_of_mem_erase (hQF w hw))
  have hsub2 : insert u R ⊆ T :=
    Finset.insert_subset hu (fun w hw => Finset.mem_of_mem_erase (hRF' w hw).1)
  have r1 := L1.reg hsub1 (fun w hw => hdeg w (hQF w hw)) no1
  have r2 := L2.reg hsub2 (fun w hw => hdeg w (hRF' w hw).1) no2
  obtain ⟨o1, o2⟩ := hG.odd L1 r1 L2 r2 (by
    have key : ∀ p ∈ insert u Q, p ∈ insert u R → p = u := by
      intro p hp hp'
      by_contra h
      exact Finset.disjoint_left.1 hdQR ((Finset.mem_insert.1 hp).resolve_left h)
        ((Finset.mem_insert.1 hp').resolve_left h)
    intro p hp q hq hp' hq'
    rw [key p hp hp', key q hq hq'])
  have hedge : ∀ i ∈ Q, ∀ j ∈ R, ¬ G.Adj i j := by
    intro i hi j hj
    exact no1 i hi j (Finset.mem_of_mem_erase (hRF' j hj).1)
      (by simp [(Finset.mem_erase.1 (hRF' j hj).1).1, (hRF' j hj).2])
  have hcard : T.card = k + l + 3 := by
    rw [hTe, Finset.card_insert_of_notMem (by simp [L1.hu, L2.hu]), Finset.card_union_of_disjoint hdQR,
      L1.tail.card, L2.tail.card, Finset.card_singleton, Finset.card_singleton]
    ring
  unfold Good
  rw [hcard, hTe, D_cut G x Q R u L1.hu L2.hu hdQR hedge, (L1.det hx0).1, (L1.det hx0).2,
    (L2.det hx0).1, (L2.det hx0).2]
  exact eight_bound hs hs1 hx o1 o2

/-- The path from `a` ends without meeting `v`. -/
def Closed (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (v a : V) : Prop :=
  ∃ z Q k, Q ⊆ F ∧ v ∉ Q ∧ Tail G {z} z Q a k ∧ (∀ i ∈ Q, ∀ j ∈ F, j ∉ Q → ¬ G.Adj i j) ∧
    deg G F z ≤ 1 ∧ (k = 0 → deg G F z = 0)

omit [Fintype V] in
lemma Closed.lift {K F : Finset V} {v a b : V} {k : ℕ} (hT : Tail G K v F a k)
    (h : Closed G K v b) : Closed G F v b := by
  obtain ⟨z, Q, l, hQ, hvQ, hT2, hno, hz, hz0⟩ := h
  have key : ∀ i ∈ Q, ∀ j ∈ F, j ∉ K → ¬ G.Adj i j := by
    intro i hi j hj hjK hadj
    exact hvQ (hT.no_adj j hj hjK i (hQ hi) hadj.symm ▸ hi)
  have hzQ : z ∈ Q := hT2.sub (Finset.mem_singleton_self z)
  have hd : deg G K z = deg G F z := deg_eq_of_closed hT.sub (key z hzQ)
  refine ⟨z, Q, l, hQ.trans hT.sub, hvQ, hT2, ?_, hd ▸ hz, hd ▸ hz0⟩
  intro i hi j hj hjQ
  by_cases hjK : j ∈ K
  · exact hno i hi j hjK hjQ
  · exact key i hi j hj hjK

lemma good_dumbbell (hG : Setup G) {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1)
    (hx : x * s = 1 - s ^ 2) {T : Finset V} {u v a : V} (hu : u ∈ T) (hv : v ∈ T.erase u)
    (hdu : deg G T u = 3) (hdv : deg G T v = 3)
    (hdeg : ∀ w ∈ T.erase u, w ≠ v → deg G T w = 2) (haT : a ∈ T) (hua : G.Adj u a)
    (hcl0 : Closed G (T.erase u) v a) : Good G x s T := by
  obtain ⟨z, Q, k, hQ, hvQ, hT, hno, hz, hz0⟩ := hcl0
  have huF : u ∉ T.erase u := Finset.notMem_erase u T
  have hNsub : ∀ S : Finset V, (∀ w ∈ S, w ∈ T ∧ G.Adj u w) → S.card ≤ 3 := by
    intro S hS
    rw [← hdu]
    exact Finset.card_le_card fun w hw => Finset.mem_filter.2 (hS w hw)
  obtain ⟨L1, huz, no1⟩ := close_loop hu subset_rfl (fun i _ j hj hj' => absurd hj hj') hdeg hua
    hQ hvQ hT hno hz hz0
  have hzT : z ∈ T := Finset.mem_of_mem_erase (hQ L1.z_mem)
  obtain ⟨b, hb, hbQ⟩ : ∃ b ∈ T.filter (G.Adj u), b ∉ Q := by
    by_contra hcon
    push Not at hcon
    have h1 : T.filter (G.Adj u) ⊆ {a, z} := by
      intro w hw
      simpa using (L1.hN w (hcon w hw)).1 (Finset.mem_filter.1 hw).2
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    unfold deg at hdu; omega
  obtain ⟨hbT, hub⟩ := Finset.mem_filter.1 hb
  have hbF : b ∈ T.erase u := Finset.mem_erase.2 ⟨hub.ne', hbT⟩
  -- `u` has no neighbours besides `a, z, b`
  have hN3 : ∀ w ∈ T, G.Adj u w → w ∉ Q → w = b := by
    intro w hw huw hwQ
    by_contra hwb
    have h2 := hNsub {a, z, b, w} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨haT, hua⟩
      · exact ⟨hzT, huz⟩
      · exact ⟨hbT, hub⟩
      · exact ⟨hw, huw⟩)
    have n1 : a ≠ b := by rintro rfl; exact hbQ L1.tail.a_mem
    have n3 : a ≠ w := by rintro rfl; exact hwQ L1.tail.a_mem
    have n4 : z ≠ b := by rintro rfl; exact hbQ L1.z_mem
    have n6 : z ≠ w := by rintro rfl; exact hwQ L1.z_mem
    have n7 : b ≠ w := fun h => hwb h.symm
    rw [Finset.card_insert_of_notMem (by simp [L1.haz, n1, n3]),
      Finset.card_insert_of_notMem (by simp [n4, n6]),
      Finset.card_insert_of_notMem (by simp [n7]), Finset.card_singleton] at h2
    omega
  obtain ⟨R, hRdef⟩ : ∃ R, R = T.erase u \ Q := ⟨_, rfl⟩
  have mR : ∀ w, w ∈ R ↔ w ∈ T.erase u ∧ w ∉ Q := fun w => by rw [hRdef, Finset.mem_sdiff]
  have hRF : R ⊆ T.erase u := fun w hw => ((mR w).1 hw).1
  have hbR : b ∈ R := (mR b).2 ⟨hbF, hbQ⟩
  have hvR : v ∈ R := (mR v).2 ⟨hv, hvQ⟩
  have huR : u ∉ R := fun h => huF (hRF h)
  have hclR : ∀ i ∈ R, ∀ j ∈ T.erase u, j ∉ R → ¬ G.Adj i j := by
    intro i hi j hj hj' hadj
    have hjQ : j ∈ Q := by by_contra h; exact hj' ((mR j).2 ⟨hj, h⟩)
    obtain ⟨h1, h2⟩ := (mR i).1 hi
    exact no1 j hjQ i (Finset.mem_of_mem_erase h1)
      (by simp [(Finset.mem_erase.1 h1).1, h2]) hadj.symm
  have hle2 : ∀ w ∈ R, w ≠ v → deg G R w ≤ 2 := fun w hw hwv =>
    (deg_mono (hRF.trans (Finset.erase_subset _ _)) w).trans (hdeg w (hRF hw) hwv).le
  have hb1 : b = v ∨ deg G R b ≤ 1 := by
    by_cases hbv : b = v
    · exact Or.inl hbv
    · have h1 := deg_erase hu hub.symm
      rw [hdeg b hbF hbv] at h1
      exact Or.inr ((deg_mono hRF b).trans (by omega))
  rcases trace v R b hbR hle2 hb1 with ⟨K, l, hT2⟩ | ⟨y, R', l, hR', hvR', hT2, hno2, hy, hy0⟩
  swap
  · obtain ⟨L2, huy, _⟩ := close_loop hu hRF (fun i hi j hj hj' _ => hclR i hi j hj hj') hdeg hub
      hR' hvR' hT2 hno2 hy hy0
    have h1 := (mR y).1 (hR' L2.z_mem)
    exact absurd (hN3 y (Finset.mem_of_mem_erase h1.1) huy h1.2).symm L2.haz
  -- `K` is two-regular
  have hKR : K ⊆ R := hT2.sub
  have hvK : v ∈ K := hT2.v_mem
  have hK : ∀ w ∈ K, deg G K w = 2 := by
    intro w hw
    have hwR := hKR hw
    by_cases hwv : w = v
    · rw [hwv]
      have h1 := hT2.deg_v
      have h2 : deg G R v = deg G (T.erase u) v := deg_eq_of_closed hRF (hclR v hvR)
      by_cases hl : l = 0
      · subst hl
        have hbv := hT2.zero.1
        have h3 := deg_erase hu (hbv ▸ hub.symm : G.Adj v u)
        simp only [if_true, add_zero] at h1
        omega
      · rw [if_neg hl] at h1
        have hvu : ¬ G.Adj v u := by
          intro h
          have := hN3 v (Finset.mem_of_mem_erase hv) h.symm hvQ
          exact hT2.a_notMem hl (this ▸ hvK)
        have h3 := deg_erase' (F := T) hvu
        omega
    · rw [deg_eq_of_closed (hKR.trans (hRF.trans (Finset.erase_subset _ _)))]
      · exact hdeg w (hRF hwR) hwv
      · intro j hj hjK hadj
        by_cases hju : j = u
        · rw [hju] at hadj
          have h1 := (mR w).1 hwR
          have hwb := hN3 w (Finset.mem_of_mem_erase h1.1) hadj.symm h1.2
          by_cases hl : l = 0
          · subst hl; exact hwv (hwb.trans hT2.zero.1)
          · exact hT2.a_notMem hl (hwb ▸ hw)
        · by_cases hjR : j ∈ R
          · exact hwv (hT2.no_adj j hjR hjK w hw hadj.symm)
          · exact hclR w hwR j (Finset.mem_erase.2 ⟨hju, hj⟩) hjR hadj
  obtain ⟨c, y, S, m, hS, L2, no2⟩ := two_reg hK hvK
  have hsub1 : insert u Q ⊆ T :=
    Finset.insert_subset hu (fun w hw => Finset.mem_of_mem_erase (hQ hw))
  have r1 := L1.reg hsub1 (fun w hw => hdeg w (hQ hw) (by rintro rfl; exact hvQ hw)) no1
  have r2 := L2.reg hS (fun w hw => hK w (hS (Finset.mem_insert_of_mem hw)))
    (fun i hi => no2 i (Finset.mem_insert_of_mem hi))
  have r3 := sdiff_reg hK no2 hS
  have hdis : Disjoint (insert u Q) K := by
    rw [Finset.disjoint_right]
    intro w hw hw'
    rcases Finset.mem_insert.1 hw' with rfl | h
    · exact huR (hKR hw)
    · exact ((mR w).1 (hKR hw)).2 h
  have hrest : K \ insert v S = ∅ := by
    by_contra h
    have h3 := excess_three hG.conn hG.edges.le (insert u Q) (insert v S)
      (K \ insert v S) (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
      (Finset.nonempty_iff_ne_empty.2 h) (hdis.mono_right hS)
      (hdis.mono_right Finset.sdiff_subset) Finset.disjoint_sdiff
    rw [W_reg r1, W_reg r2, W_reg r3] at h3
    omega
  have hKe : K = insert v S :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hrest) hS
  obtain ⟨o1, o2⟩ := hG.odd L1 r1 L2 r2
    (fun p hp _ _ hp' _ => absurd (hS hp') (Finset.disjoint_left.1 hdis hp))
  have hdQR : Disjoint Q R := Finset.disjoint_right.2 fun w hw => ((mR w).1 hw).2
  have hTe : T = insert u (Q ∪ R) := by
    rw [hRdef, Finset.union_sdiff_of_subset hQ, Finset.insert_erase hu]
  have hedge : ∀ i ∈ Q, ∀ j ∈ R, ¬ G.Adj i j := by
    intro i hi j hj
    have h1 := (mR j).1 hj
    exact no1 i hi j (Finset.mem_of_mem_erase h1.1) (by simp [(Finset.mem_erase.1 h1.1).1, h1.2])
  have hT3 : Tail G K v (insert u R) u (l + 1) := Tail.cons u hT2 huR hub (by
    intro w hw huw
    have h1 := (mR w).1 hw
    exact hN3 w (Finset.mem_of_mem_erase h1.1) huw h1.2)
  have e1 := (hT2.det hx0).1
  have e2 := (hT3.det hx0).1
  have hKv : K.erase v = S := by rw [hKe, Finset.erase_insert L2.hu]
  rw [hKv, (L2.det hx0).2] at e1 e2
  rw [hKe, (L2.det hx0).1] at e1 e2
  have hcard : T.card = (k + 2) + (m + 2) + l := by
    have h1 : T = insert u Q ∪ R := by rw [hTe, Finset.insert_union]
    have h2 : Disjoint (insert u Q) R := Finset.disjoint_insert_left.2 ⟨huR, hdQR⟩
    rw [h1, Finset.card_union_of_disjoint h2, L1.card, hT2.card, hKe, L2.card]
    ring
  have key : D G x T = (P x (l + 2) : ℂ) * (cyc x k * cyc x m)
        + P x (l + 1) * (cyc x k * P x (m + 3) + P x (k + 3) * cyc x m)
        + P x l * (P x (k + 3) * P x (m + 3)) := by
    rw [hTe, D_cut G x Q R u L1.hu huR hdQR hedge, (L1.det hx0).1, (L1.det hx0).2, e1, e2,
      P_step x (l + 1), P_step x l]
    push_cast
    ring
  unfold Good
  rw [key, hcard]
  exact dumbbell_bound hx0.le hs hs1 hx o1 o2 l

omit [Fintype V] in
/-- A neighbour of `u` in `F` other than the end of the path lies in the base of the path. -/
lemma Tail.base_mem {K F : Finset V} {v a b : V} {k : ℕ} (h : Tail G K v F a k) (hb : b ∈ F)
    (hba : b ≠ a) (hb1 : b = v ∨ deg G F b ≤ 1) : b ∈ K := by
  rcases hb1 with rfl | hb1
  · exact h.v_mem
  · by_contra hcon
    have := h.interior.2 b hb hcon hba
    omega

lemma good_theta (hG : Setup G) {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1)
    (hx : x * s = 1 - s ^ 2) {T : Finset V} {u v : V} (hu : u ∈ T) (hv : v ∈ T.erase u)
    (hdu : deg G T u = 3) (hdv : deg G T v = 3)
    (hdeg : ∀ w ∈ T.erase u, w ≠ v → deg G T w = 2)
    (hncl : ∀ a ∈ T, G.Adj u a → ¬ Closed G (T.erase u) v a) : Good G x s T := by
  have huF : u ∉ T.erase u := Finset.notMem_erase u T
  have hvT : v ∈ T := Finset.mem_of_mem_erase hv
  have hW : W G T = 2 * T.card + 2 := by
    unfold W
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv, hdu, hdv,
      Finset.sum_congr rfl (fun w hw => hdeg w (Finset.mem_of_mem_erase hw)
        (Finset.ne_of_mem_erase hw)), Finset.sum_const, Finset.card_erase_of_mem hv,
      Finset.card_erase_of_mem hu]
    have h1 : 0 < (T.erase u).card := Finset.card_pos.2 ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hu] at h1
    simp only [smul_eq_mul]; omega
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.1 hdu
  have mN : ∀ w, (w ∈ T ∧ G.Adj u w) ↔ (w = a ∨ w = b ∨ w = c) := by
    intro w
    rw [← Finset.mem_filter, hN]; simp
  have ha := (mN a).2 (Or.inl rfl)
  have hb := (mN b).2 (Or.inr (Or.inl rfl))
  have hc := (mN c).2 (Or.inr (Or.inr rfl))
  have hF : ∀ w, w ∈ T → G.Adj u w → w ∈ T.erase u ∧ (w = v ∨ deg G (T.erase u) w ≤ 1) := by
    intro w hw h
    have h1 : w ∈ T.erase u := Finset.mem_erase.2 ⟨h.ne', hw⟩
    refine ⟨h1, ?_⟩
    by_cases hwv : w = v
    · exact Or.inl hwv
    · have h2 := deg_erase hu h.symm
      rw [hdeg w h1 hwv] at h2
      exact Or.inr (by omega)
  have hle : ∀ w ∈ T.erase u, w ≠ v → deg G (T.erase u) w ≤ 2 := fun w hw hwv =>
    (deg_mono (Finset.erase_subset _ _) w).trans (hdeg w hw hwv).le
  obtain ⟨haF, ha1⟩ := hF a ha.1 ha.2
  obtain ⟨hbF, hb1⟩ := hF b hb.1 hb.2
  obtain ⟨hcF, hc1⟩ := hF c hc.1 hc.2
  obtain ⟨K₁, k, t1⟩ := (trace v (T.erase u) a haF hle ha1).resolve_right
    (fun h => hncl a ha.1 ha.2 h)
  have lift1 : ∀ w, (w = v ∨ deg G (T.erase u) w ≤ 1) → (w = v ∨ deg G K₁ w ≤ 1) := fun w h =>
    h.imp id (fun h => (deg_mono t1.sub w).trans h)
  have hbK := t1.base_mem hbF hab.symm hb1
  have hcK := t1.base_mem hcF hac.symm hc1
  obtain ⟨K₂, l, t2⟩ := (trace v K₁ b hbK
    (fun w hw hwv => (deg_mono t1.sub w).trans (hle w (t1.sub hw) hwv)) (lift1 b hb1)).resolve_right
    (fun h => hncl b hb.1 hb.2 (Closed.lift t1 h))
  have lift2 : ∀ w, (w = v ∨ deg G (T.erase u) w ≤ 1) → (w = v ∨ deg G K₂ w ≤ 1) := fun w h =>
    h.imp id (fun h => (deg_mono (t2.sub.trans t1.sub) w).trans h)
  have hcK' := t2.base_mem hcK hbc.symm (lift1 c hc1)
  obtain ⟨K₃, m, t3⟩ := (trace v K₂ c hcK'
    (fun w hw hwv => (deg_mono (t2.sub.trans t1.sub) w).trans
      (hle w (t1.sub (t2.sub hw)) hwv)) (lift2 c hc1)).resolve_right
    (fun h => hncl c hc.1 hc.2 (Closed.lift t1 (Closed.lift t2 h)))
  -- at most one of the paths is trivial
  have za : k = 0 → a = v := by rintro rfl; exact t1.zero.1
  have zb : l = 0 → b = v := by rintro rfl; exact t2.zero.1
  have zc : m = 0 → c = v := by rintro rfl; exact t3.zero.1
  have za' : k ≠ 0 → a ≠ v := fun h h' => t1.a_notMem h (h' ▸ t1.v_mem)
  have zb' : l ≠ 0 → b ≠ v := fun h h' => t2.a_notMem h (h' ▸ t2.v_mem)
  have zc' : m ≠ 0 → c ≠ v := fun h h' => t3.a_notMem h (h' ▸ t3.v_mem)
  have hkl : ¬ (k = 0 ∧ l = 0) := fun h => hab ((za h.1).trans (zb h.2).symm)
  have hkm : ¬ (k = 0 ∧ m = 0) := fun h => hac ((za h.1).trans (zc h.2).symm)
  have hlm : ¬ (l = 0 ∧ m = 0) := fun h => hbc ((zb h.1).trans (zc h.2).symm)
  -- `v` has no neighbours in `K₃`
  have hv3 : deg G K₃ v = 0 := by
    have d1 := t1.deg_v
    have d2 := t2.deg_v
    have d3 := t3.deg_v
    by_cases hadj : G.Adj v u
    · have d4 := deg_erase hu hadj
      split_ifs at d1 d2 d3 <;> omega
    · have d4 := deg_erase' (F := T) hadj
      have hk : k ≠ 0 := fun h => hadj (za h ▸ ha.2.symm)
      have hl : l ≠ 0 := fun h => hadj (zb h ▸ hb.2.symm)
      have hm : m ≠ 0 := fun h => hadj (zc h ▸ hc.2.symm)
      rw [if_neg hk] at d1
      rw [if_neg hl] at d2
      rw [if_neg hm] at d3
      omega
  have h3T : K₃ ⊆ T := t3.sub.trans (t2.sub.trans (t1.sub.trans (Finset.erase_subset _ _)))
  have hvK3 : v ∈ K₃ := t3.v_mem
  have key : ∀ w ∈ K₃.erase v, ∀ j ∈ T, j ∉ K₃.erase v → ¬ G.Adj w j := by
    intro w hw j hj hj' hadj
    obtain ⟨hwv, hw3⟩ := Finset.mem_erase.1 hw
    by_cases hj3 : j ∈ K₃
    · have hjv : j = v := by
        by_contra h; exact hj' (Finset.mem_erase.2 ⟨h, hj3⟩)
      have := deg_pos (S := K₃) hw3 (hjv ▸ hadj.symm : G.Adj v w)
      omega
    · by_cases hju : j = u
      · rw [hju] at hadj
        rcases (mN w).1 ⟨h3T hw3, hadj.symm⟩ with h | h | h
        · by_cases hk : k = 0
          · exact hwv (h.trans (za hk))
          · exact t1.a_notMem hk (h ▸ t2.sub (t3.sub hw3))
        · by_cases hl : l = 0
          · exact hwv (h.trans (zb hl))
          · exact t2.a_notMem hl (h ▸ t3.sub hw3)
        · by_cases hm : m = 0
          · exact hwv (h.trans (zc hm))
          · exact t3.a_notMem hm (h ▸ hw3)
      · have hjF : j ∈ T.erase u := Finset.mem_erase.2 ⟨hju, hj⟩
        by_cases hj1 : j ∈ K₁
        · by_cases hj2 : j ∈ K₂
          · exact hwv (t3.no_adj j hj2 hj3 w hw3 hadj.symm)
          · exact hwv (t2.no_adj j hj1 hj2 w (t3.sub hw3) hadj.symm)
        · exact hwv (t1.no_adj j hjF hj1 w (t2.sub (t3.sub hw3)) hadj.symm)
  have hsub : K₃.erase v ⊆ T := (Finset.erase_subset _ _).trans h3T
  have hu3 : u ∉ K₃ := fun h => huF (t1.sub (t2.sub (t3.sub h)))
  have hemp : K₃.erase v = ∅ := by
    refine no_rest hG hsub hW (fun w hw => ?_) key hu (fun h => hu3 (Finset.mem_of_mem_erase h))
    rw [deg_eq_of_closed hsub (key w hw)]
    obtain ⟨hwv, hw3⟩ := Finset.mem_erase.1 hw
    exact hdeg w (t1.sub (t2.sub (t3.sub hw3))) hwv
  have hK3 : K₃ = {v} := by
    have h := Finset.insert_erase hvK3
    rw [hemp] at h
    simpa using h.symm
  rw [hK3] at t3
  have hSp : Spider G v (T.erase u) a b c k l m := ⟨K₁, K₂, t1, t2, t3⟩
  -- the three lengths do not all have the same parity
  have hpar : ¬ (k % 2 = l % 2 ∧ k % 2 = m % 2) := by
    rintro ⟨p1, p2⟩
    obtain ⟨χ₃, _, g3, h3⟩ := t3.color (fun _ => true) (by
      intro i hi j hj hadj
      rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj] at hadj
      exact absurd hadj (G.loopless.irrefl _))
    have hv3' : χ₃ v = true := by
      have := ‹∀ w ∈ ({v} : Finset V), χ₃ w = (fun _ => true) w› v (Finset.mem_singleton_self v)
      simpa using this
    obtain ⟨χ₂, e2, g2, h2⟩ := t2.color χ₃ g3
    obtain ⟨χ₁, e1, g1, h1⟩ := t1.color χ₂ g2
    have hv2 : χ₂ v = true := (e2 v t2.v_mem).trans hv3'
    have hc' : χ₁ c = χ₃ c := (e1 c hcK).trans (e2 c hcK')
    have hb' : χ₁ b = χ₂ b := e1 b hbK
    have q1 : Even k ↔ Even l := by rw [Nat.even_iff, Nat.even_iff]; omega
    have q2 : Even k ↔ Even m := by rw [Nat.even_iff, Nat.even_iff]; omega
    rw [hv2] at h1
    rw [hv3'] at h2
    rw [← hb'] at h2
    rw [← hc'] at h3
    simp only [← q1] at h2
    simp only [← q2] at h3
    have hT' : Proper G (Function.update χ₁ u (!(if Even k then true else !true))) (insert u (T.erase u)) := by
      refine g1.insert huF _ ?_
      intro i hi hadj
      rw [Bool.not_not]
      rcases (mN i).1 ⟨Finset.mem_of_mem_erase hi, hadj⟩ with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    rw [Finset.insert_erase hu] at hT'
    obtain ⟨χ', hχ'⟩ := color_ext hG.conn T ⟨u, hu⟩ _ hT' (by rw [hG.edges, hW]; omega)
    exact hG.nocol χ' hχ'
  have hf : (T.erase u).filter (G.Adj u) = {a, b, c} := by
    rw [← hN]
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  have hcard : T.card = k + l + m + 2 := by
    have h1 := hSp.card
    have h2 := Finset.card_erase_add_one hu
    omega
  have hD := theta_det hx0 hSp huF hab hac hbc hf
  rw [Finset.insert_erase hu] at hD
  unfold Good
  rw [hD, hcard]
  exact theta_bound hs hs1 hx hkl hkm hlm hpar

lemma sum_two {F : Finset V} {f : V → ℕ} (h2 : ∀ w ∈ F, 2 ≤ f w) {w : V} (hw : w ∈ F) :
    f w + 2 * F.card ≤ (∑ i ∈ F, f i) + 2 := by
  rw [← Finset.add_sum_erase _ _ hw]
  have h1 : (F.erase w).card • 2 ≤ ∑ i ∈ F.erase w, f i :=
    Finset.card_nsmul_le_sum _ _ _ (fun i hi => h2 i (Finset.mem_of_mem_erase hi))
  have h3 := Finset.card_erase_add_one hw
  simp only [smul_eq_mul] at h1
  omega

/-- The bound holds for every core. -/
lemma good_core (hG : Setup G) {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1)
    (hx : x * s = 1 - s ^ 2) {T : Finset V} (hT : IsCore G T) : Good G x s T := by
  have h2 : ∀ w ∈ T, 2 ≤ deg G T w := by
    intro w hw
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hT w hw
    exact Finset.one_lt_card.2 ⟨p, Finset.mem_filter.2 ⟨hp, h1⟩, q, Finset.mem_filter.2 ⟨hq, h2⟩, hpq⟩
  by_cases hne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    unfold Good
    rw [D_empty]
    apply small_limF hs hs1
    have : 0 ≤ (s ^ 2) ^ 3 := by positivity
    simp only [norm_one, Finset.card_empty, pow_zero, mul_one]
    nlinarith
  have hW : W G T ≤ 2 * T.card + 2 := by
    have := excess_mono hG.conn T hne
    rw [hG.edges] at this; omega
  by_cases hreg : ∀ w ∈ T, deg G T w = 2
  · exact good_reg hG hx0 hs hs1 hx hreg hne
  push Not at hreg
  obtain ⟨u, hu, hu2⟩ := hreg
  have hu3 := h2 u hu
  have h2F : ∀ w ∈ T.erase u, 2 ≤ deg G T w := fun w hw => h2 w (Finset.mem_of_mem_erase hw)
  have hsum : W G T = deg G T u + ∑ w ∈ T.erase u, deg G T w := (Finset.add_sum_erase _ _ hu).symm
  have hcF := Finset.card_erase_add_one hu
  have hu4 := sum_two h2 hu
  have hWdef : ∑ i ∈ T, deg G T i = W G T := rfl
  rw [hWdef] at hu4
  by_cases h4 : deg G T u = 4
  · refine good_four hG hx0 hs hs1 hx hu h4 (fun w hw => ?_)
    have h5 := sum_two h2F hw
    have h6 := h2F w hw
    omega
  have h3 : deg G T u = 3 := by omega
  have hex : ∃ v ∈ T.erase u, deg G T v ≠ 2 := by
    by_contra hcon
    push Not at hcon
    have h5 : ∑ w ∈ T.erase u, deg G T w = (T.erase u).card * 2 := by
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
    obtain ⟨r, hr⟩ := W_even (G := G) T
    omega
  obtain ⟨v, hv, hv2⟩ := hex
  have hv3 := h2F v hv
  have hv4 := sum_two h2F hv
  have h5 : deg G T v = 3 := by omega
  have hsum2 : ∑ w ∈ T.erase u, deg G T w
      = deg G T v + ∑ w ∈ (T.erase u).erase v, deg G T w := (Finset.add_sum_erase _ _ hv).symm
  have hcF2 := Finset.card_erase_add_one hv
  have hdeg : ∀ w ∈ T.erase u, w ≠ v → deg G T w = 2 := by
    intro w hw hwv
    have hw' : w ∈ (T.erase u).erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
    have h6 := sum_two (F := (T.erase u).erase v) (f := deg G T)
      (fun i hi => h2F i (Finset.mem_of_mem_erase hi)) hw'
    have h7 := h2F w hw
    omega
  by_cases hcl : ∃ a ∈ T, G.Adj u a ∧ Closed G (T.erase u) v a
  · obtain ⟨a, haT, hua, hcl⟩ := hcl
    exact good_dumbbell hG hx0 hs hs1 hx hu hv h3 h5 hdeg haT hua hcl
  · push Not at hcl
    exact good_theta hG hx0 hs hs1 hx hu hv h3 h5 hdeg hcl

/-! ### The extremal graph -/

/-- Lower bound for two hexagons joined by a path, `l` even. -/
lemma pn_bound {x s : ℝ} (hx0 : 0 < x) (hs : 0 < s) (hs1 : s < 1) (hx : x * s = 1 - s ^ 2)
    {l : ℕ} (hl : Even l) :
    limF (s ^ 2) < ‖(P x (l + 2) : ℂ) * (cyc x 4 * cyc x 4)
        + P x (l + 1) * (cyc x 4 * P x (4 + 3) + P x (4 + 3) * cyc x 4)
        + P x l * (P x (4 + 3) * P x (4 + 3))‖ * s ^ ((4 + 2) + (4 + 2) + l) * (1 + s ^ 2) ^ 3 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x * P x (4 + 3) + 2 * P x (4 + 2) + 2 := ⟨_, rfl⟩
  have hcyc : cyc x 4 = c := by
    rw [cyc, I_pow_zero (by norm_num), hc]; push_cast; ring
  have hq0 : 0 < s ^ 2 := by positivity
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  have hP : ∀ k, 0 ≤ P x k := fun k => (P_nonneg hx0.le k).1
  have hc0 : 0 ≤ c := by
    rw [hc]
    have := hP (4 + 3)
    have := hP (4 + 2)
    positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = P x (l + 2) * (c * c)
      + P x (l + 1) * (c * P x (4 + 3) + P x (4 + 3) * c) + P x l * (P x (4 + 3) * P x (4 + 3)) :=
    ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    have := hP (4 + 3)
    have := hP (l + 2)
    have := hP (l + 1)
    have := hP l
    positivity
  have e : (P x (l + 2) : ℂ) * (cyc x 4 * cyc x 4)
        + P x (l + 1) * (cyc x 4 * P x (4 + 3) + P x (4 + 3) * cyc x 4)
        + P x l * (P x (4 + 3) * P x (4 + 3)) = (R : ℂ) := by
    rw [hcyc, hR]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg hR0]
  have a1 : c * s ^ 6 = (1 + (s ^ 2) ^ 3) ^ 2 := by
    have := cyc_real hx 4
    rw [hc]
    calc (x * P x (4 + 3) + 2 * P x (4 + 2) + 2) * s ^ 6
        = (x * P x (4 + 3) + 2 * P x (4 + 2)) * s ^ (4 + 2) + 2 * s ^ 6 := by ring
      _ = _ := by rw [this]; ring
  have a2 : P x (4 + 3) * s ^ 6 * (1 + s ^ 2) = s * (1 - (s ^ 2) ^ 6) := by
    have := (P_closed hx 6).1
    rw [show (6 : ℕ) + 1 = 4 + 3 from rfl] at this
    rw [this]; ring
  have b1 : P x (l + 2) * s ^ l * (1 + s ^ 2) = 1 + s ^ 2 * (s ^ 2) ^ l := by
    rw [P_closed2 hx l, hl.neg_pow]
  have b2 : P x (l + 1) * s ^ l * (1 + s ^ 2) = s * (1 - (s ^ 2) ^ l) := by
    rw [(P_closed hx l).1, hl.neg_pow]
  have b3 : P x l * s ^ l * (1 + s ^ 2) = s ^ 2 + (s ^ 2) ^ l := by
    rw [(P_closed hx l).2, hl.neg_pow]
  have key : R * s ^ ((4 + 2) + (4 + 2) + l) * (1 + s ^ 2) ^ 3
      = limF (s ^ 2) + (s ^ 2) ^ (l + 3) * ((s ^ 2) ^ 3 + 1) ^ 2
          * (1 + 2 * (s ^ 2) ^ 2 + (s ^ 2) ^ 3) ^ 2 := by
    calc R * s ^ ((4 + 2) + (4 + 2) + l) * (1 + s ^ 2) ^ 3
        = (P x (l + 2) * s ^ l * (1 + s ^ 2)) * (c * s ^ 6) ^ 2 * (1 + s ^ 2) ^ 2
          + 2 * (P x (l + 1) * s ^ l * (1 + s ^ 2)) * (c * s ^ 6)
              * (P x (4 + 3) * s ^ 6 * (1 + s ^ 2)) * (1 + s ^ 2)
          + (P x l * s ^ l * (1 + s ^ 2)) * (P x (4 + 3) * s ^ 6 * (1 + s ^ 2)) ^ 2 := by
            rw [hR]; ring
      _ = _ := by rw [a1, a2, b1, b2, b3, limF]; ring
  rw [key]
  have : 0 < (s ^ 2) ^ (l + 3) * ((s ^ 2) ^ 3 + 1) ^ 2
          * (1 + 2 * (s ^ 2) ^ 2 + (s ^ 2) ^ 3) ^ 2 := by positivity
  linarith

/-- The vertices with labels in `[a, b)`. -/
def Iv {n : ℕ} (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => a ≤ i.val ∧ i.val < b

lemma mem_Iv {n a b : ℕ} {i : Fin n} : i ∈ (Iv a b : Finset (Fin n)) ↔ a ≤ i.val ∧ i.val < b := by
  simp [Iv]

/-- Adjacency in two hexagons `0..5`, `6..11` joined by the path `12..n-1`. -/
def TwoHex {n : ℕ} (K : SimpleGraph (Fin n)) : Prop := ∀ i j : Fin n, K.Adj i j ↔ i.val ≠ j.val ∧
  (((i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
    (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
    (12 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = n - 1)) ∨
   ((j.val < 6 ∧ i.val = (j.val + 1) % 6) ∨
    (6 ≤ j.val ∧ j.val < 12 ∧ i.val = (j.val - 6 + 1) % 6 + 6) ∨
    (12 ≤ j.val ∧ i.val = j.val + 1) ∨ (j.val = 0 ∧ i.val = 12) ∨ (j.val = 6 ∧ i.val = n - 1)))

/-- Adjacency inside one of the hexagons, `t = 0` or `t = 6`. -/
lemma hex_adj {n : ℕ} (hn : 14 ≤ n) {K : SimpleGraph (Fin n)} (hK : TwoHex K) {t : ℕ}
    (ht : t = 0 ∨ t = 6) {i j : Fin n} (hi : t ≤ i.val) (hi' : i.val < t + 6) (hj : t ≤ j.val)
    (hj' : j.val < t + 6) : K.Adj i j ↔ (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
      (i.val = t ∧ j.val = t + 5) ∨ (j.val = t ∧ i.val = t + 5)) := by
  rw [hK]
  generalize i.val = p at *
  generalize j.val = q at *
  rcases ht with rfl | rfl
  · have h1 : p < 6 := by omega
    have h2 : q < 6 := by omega
    constructor
    · rintro ⟨h0, (h | h | h | h | h) | (h | h | h | h | h)⟩ <;> omega
    · rintro (h | h | h | h)
      · exact ⟨by omega, Or.inl (Or.inl (by omega))⟩
      · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨by omega, Or.inl (Or.inl (by omega))⟩
  · constructor
    · rintro ⟨h0, (h | h | h | h | h) | (h | h | h | h | h)⟩ <;> omega
    · rintro (h | h | h | h)
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl (by omega)))⟩

lemma hex_path {n : ℕ} (hn : 14 ≤ n) {K : SimpleGraph (Fin n)} (hK : TwoHex K) {t : ℕ}
    (ht : t = 0 ∨ t = 6) {z : Fin n} (hz : z.val = t + 5) : ∀ k, k ≤ 4 → ∀ a : Fin n,
      a.val + k = t + 5 → Tail K {z} z (Iv a.val (t + 6)) a k := by
  intro k
  induction k with
  | zero =>
    intro _ a ha
    have haz : a = z := Fin.ext (by omega)
    have e : (Iv a.val (t + 6) : Finset (Fin n)) = {z} := by
      ext i
      rw [mem_Iv, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [e, haz]
    exact Tail.nil (Finset.mem_singleton_self _)
  | succ k ih =>
    intro hk a ha
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
    have e : (Iv a.val (t + 6) : Finset (Fin n)) = insert a (Iv b.val (t + 6)) := by
      ext i
      rw [Finset.mem_insert, mem_Iv, mem_Iv, Fin.ext_iff]
      omega
    rw [e]
    refine Tail.cons a (ih (by omega) b (by omega)) ?_ ?_ ?_
    · rw [mem_Iv]; omega
    · rw [hex_adj hn hK ht (by omega) (by omega) (by omega) (by omega)]; omega
    · intro w hw hadj
      rw [mem_Iv] at hw
      rw [hex_adj hn hK ht (by omega) (by omega) (by omega) (by omega)] at hadj
      rw [Fin.ext_iff]
      omega

/-- One of the hexagons, `t = 0` or `t = 6`. -/
lemma hex_loop {n : ℕ} (hn : 14 ≤ n) {K : SimpleGraph (Fin n)} (hK : TwoHex K) {t : ℕ}
    (ht : t = 0 ∨ t = 6) {u a z : Fin n} (hu : u.val = t) (ha : a.val = t + 1)
    (hz : z.val = t + 5) : Loop K u a z (Iv (t + 1) (t + 6)) 4 := by
  refine ⟨ha ▸ hex_path hn hK ht hz 4 le_rfl a (by omega), ?_, ?_, ?_⟩
  · rw [mem_Iv]; omega
  · rw [Ne, Fin.ext_iff]; omega
  · intro w hw
    rw [mem_Iv] at hw
    rw [hex_adj hn hK ht (by omega) (by omega) (by omega) (by omega), Fin.ext_iff, Fin.ext_iff]
    omega

/-- Adjacency from the path to the second hexagon and the path. -/
lemma path_adj {n : ℕ} {K : SimpleGraph (Fin n)} (hK : TwoHex K) {i j : Fin n}
    (hi : 12 ≤ i.val) (hj : 6 ≤ j.val) (hij : i.val < j.val ∨ j.val < 12) :
    K.Adj i j ↔ (j.val = i.val + 1 ∨ (j.val = 6 ∧ i.val = n - 1)) := by
  rw [hK]
  have := i.isLt
  have := j.isLt
  generalize i.val = p at *
  generalize j.val = q at *
  constructor
  · rintro ⟨h0, (h | h | h | h | h) | (h | h | h | h | h)⟩ <;> omega
  · rintro (h | h)
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨hi, h⟩)))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

/-- The path from the second hexagon. -/
lemma hex_tail {n : ℕ} {K : SimpleGraph (Fin n)} (hK : TwoHex K) {v : Fin n} (hv : v.val = 6) :
    ∀ k, k + 13 ≤ n → ∀ a : Fin n, a.val + k + 1 = n →
      Tail K (Iv 6 12) v (Iv 6 12 ∪ Iv a.val n) a (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk a ha
    have e : (Iv 6 12 ∪ Iv a.val n : Finset (Fin n)) = insert a (Iv 6 12) := by
      ext i
      have := i.isLt
      rw [Finset.mem_insert, Finset.mem_union, mem_Iv, mem_Iv, Fin.ext_iff]
      omega
    rw [e]
    refine Tail.cons a (Tail.nil (mem_Iv.2 (by omega))) ?_ ?_ ?_
    · rw [mem_Iv]; omega
    · rw [path_adj hK (by omega) (by omega) (by omega)]; omega
    · intro w hw hadj
      rw [mem_Iv] at hw
      rw [path_adj hK (by omega) (by omega) (by omega)] at hadj
      rw [Fin.ext_iff]
      omega
  | succ k ih =>
    intro hk a ha
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
    have e : (Iv 6 12 ∪ Iv a.val n : Finset (Fin n)) = insert a (Iv 6 12 ∪ Iv b.val n) := by
      ext i
      have := i.isLt
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union, mem_Iv, mem_Iv, mem_Iv, Fin.ext_iff]
      omega
    rw [e]
    refine Tail.cons a (ih (by omega) b (by omega)) ?_ ?_ ?_
    · rw [Finset.mem_union, mem_Iv, mem_Iv]; omega
    · rw [path_adj hK (by omega) (by omega) (by omega)]; omega
    · intro w hw hadj
      have := w.isLt
      rw [Finset.mem_union, mem_Iv, mem_Iv] at hw
      rw [path_adj hK (by omega) (by omega) (by omega)] at hadj
      rw [Fin.ext_iff]
      omega

lemma hex_det {n : ℕ} (hn : 14 ≤ n) {K : SimpleGraph (Fin n)} [DecidableRel K.Adj] (hK : TwoHex K)
    {x : ℝ} (hx0 : 0 < x) {l : ℕ} (hl : n = l + 12) :
    D K x Finset.univ = (P x (l + 2) : ℂ) * (cyc x 4 * cyc x 4)
        + P x (l + 1) * (cyc x 4 * P x (4 + 3) + P x (4 + 3) * cyc x 4)
        + P x l * (P x (4 + 3) * P x (4 + 3)) := by
  obtain ⟨u, huv⟩ : ∃ u : Fin n, u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val = 0 + 1 := ⟨⟨0 + 1, by omega⟩, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 + 5 := ⟨⟨0 + 5, by omega⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v.val = 6 := ⟨⟨6, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = 6 + 1 := ⟨⟨6 + 1, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val = 6 + 5 := ⟨⟨6 + 5, by omega⟩, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val = 12 := ⟨⟨12, by omega⟩, rfl⟩
  have L1 := hex_loop hn hK (Or.inl rfl) huv ha hz
  have L2 := hex_loop hn hK (Or.inr rfl) hv hb hy
  have T1 := hex_tail hK hv (l - 1) (by omega) p (by omega)
  rw [show l - 1 + 1 = l by omega] at T1
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n), Q = Iv (0 + 1) (0 + 6) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = Iv 6 12 ∪ Iv p.val n := ⟨_, rfl⟩
  rw [← hQ] at L1
  rw [← hR] at T1
  have mQ : ∀ w, w ∈ Q ↔ 1 ≤ w.val ∧ w.val < 6 := fun w => by rw [hQ, mem_Iv]
  have mR : ∀ w, w ∈ R ↔ 6 ≤ w.val := by
    intro w
    have := w.isLt
    rw [hR, Finset.mem_union, mem_Iv, mem_Iv]
    omega
  have huR : u ∉ R := by rw [mR]; omega
  have hd : Disjoint Q R := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [mQ] at hw; rw [mR] at hw'; omega
  have hedge : ∀ i ∈ Q, ∀ j ∈ R, ¬ K.Adj i j := by
    intro i hi j hj hadj
    rw [mQ] at hi; rw [mR] at hj; rw [hK] at hadj
    obtain ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩ := hadj <;> omega
  have hun : (Finset.univ : Finset (Fin n)) = insert u (Q ∪ R) := by
    ext w
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_union, mQ, mR, Fin.ext_iff, huv]
    omega
  have T2 : Tail K (Iv 6 12) v (insert u R) u (l + 1) := by
    refine Tail.cons u T1 huR ?_ ?_
    · rw [hK, huv, hp]
      exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · intro w hw hadj
      rw [hK, huv] at hadj
      rw [mR] at hw
      rw [Fin.ext_iff]
      obtain ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩ := hadj <;> omega
  have hK2 : (Iv 6 12 : Finset (Fin n)) = insert v (Iv (6 + 1) (6 + 6)) := by
    ext w
    rw [Finset.mem_insert, mem_Iv, mem_Iv, Fin.ext_iff]
    omega
  have e1 := (T1.det hx0).1
  have e2 := (T2.det hx0).1
  have e3 := (L2.det hx0).1
  have e4 := (L2.det hx0).2
  rw [hK2, Finset.erase_insert L2.hu, e3, e4] at e1 e2
  rw [hun, D_cut K x Q R u L1.hu huR hd hedge, (L1.det hx0).1, (L1.det hx0).2, e1, e2,
    P_step x (l + 1), P_step x l]
  push_cast
  ring

/-! ### Conclusion -/

/-- Step `H3` in terms of the determinants `D`. -/
theorem main_ineq {n : ℕ} (hn : 14 ≤ n) (he : Even n) (G K : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel K.Adj] (hK : TwoHex K) (hconn : G.Connected)
    (hcard : G.edgeSet.ncard = n + 1) {u v : Fin n} (c : G.Walk u u) (d : G.Walk v v)
    (e : Sym2 (Fin n)) (hc : c.IsCycle) (hco : Odd c.length) (hdo : Odd d.length)
    (hec : e ∈ c.edges) (hed : e ∉ d.edges) {x : ℝ} (hx0 : 0 < x) :
    ‖D G x Finset.univ‖ < ‖D K x Finset.univ‖ := by
  have hE : W G Finset.univ = 2 * Fintype.card (Fin n) + 2 := by
    rw [W_univ G hcard, Fintype.card_fin]; ring
  have hC := conn_of_connected hconn
  have hG : Setup G :=
    { conn := hC
      edges := hE
      nocol := fun χ hχ => no_odd hχ c hco
      noeven := fun h1 hne hχ hdeg hne2 hcap =>
        loop_contra hC hE.le h1 hne hχ hdeg hne2 hcap c d hc hco hdo e hec hed }
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (x + Real.sqrt (x ^ 2 + 4)) / 2 := ⟨_, rfl⟩
  have hsq : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hY0 : 0 < Y := by
    have := Real.sqrt_nonneg (x ^ 2 + 4)
    rw [hY]; linarith
  have hYY : Y * Y = x * Y + 1 := by rw [hY]; linear_combination hsq / 4
  have hY1 : 1 < Y := by
    by_contra h
    have h1 : Y ≤ 1 := not_lt.1 h
    have h2 : 0 < x * Y := mul_pos hx0 hY0
    nlinarith
  have hYi : Y * Y⁻¹ = 1 := mul_inv_cancel₀ hY0.ne'
  obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = Y⁻¹ := ⟨_, rfl⟩
  rw [← hs'] at hYi
  have hs : 0 < s := by rw [hs']; positivity
  have hs1 : s < 1 := by rw [hs']; exact inv_lt_one_of_one_lt₀ hY1
  have hxY : x = Y - Y⁻¹ := by
    rw [← hs']
    linear_combination (-s) * hYY + (Y - x) * hYi
  have hxs : x * s = 1 - s ^ 2 := by
    rw [hxY, ← hs']; linear_combination hYi
  have hq : 0 < (1 + s ^ 2) ^ 3 := by positivity
  have hF : 0 ≤ limF (s ^ 2) := by unfold limF; positivity
  have hpow : ∀ t : ℕ, s ^ t * Y ^ t = 1 := by
    intro t; rw [← mul_pow, mul_comm s Y, hYi, one_pow]
  have h1 : ‖D G x Finset.univ‖ ≤ limF (s ^ 2) / (1 + s ^ 2) ^ 3 * Y ^ (Finset.univ : Finset (Fin n)).card := by
    refine prune G hY1 hxY (div_nonneg hF hq.le) Finset.univ (fun T _ hT => ?_)
    have h2 := good_core hG hx0 hs hs1 hxs hT
    unfold Good at h2
    have h3 : ‖D G x T‖ * s ^ T.card ≤ limF (s ^ 2) / (1 + s ^ 2) ^ 3 := (le_div_iff₀ hq).2 h2
    calc ‖D G x T‖ = ‖D G x T‖ * s ^ T.card * Y ^ T.card := by rw [mul_assoc, hpow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  obtain ⟨l, hl⟩ : ∃ l, n = l + 12 := ⟨n - 12, by omega⟩
  have hle : Even l := by
    rw [Nat.even_iff] at he ⊢; omega
  have h4 := pn_bound hx0 hs hs1 hxs hle
  rw [← hex_det hn hK hx0 hl, show (4 + 2) + (4 + 2) + l = n by omega] at h4
  have h5 : limF (s ^ 2) / (1 + s ^ 2) ^ 3 < ‖D K x Finset.univ‖ * s ^ n := (div_lt_iff₀ hq).2 h4
  rw [Finset.card_univ, Fintype.card_fin] at h1
  calc ‖D G x Finset.univ‖ ≤ limF (s ^ 2) / (1 + s ^ 2) ^ 3 * Y ^ n := h1
    _ < ‖D K x Finset.univ‖ * s ^ n * Y ^ n := mul_lt_mul_of_pos_right h5 (by positivity)
    _ = ‖D K x Finset.univ‖ := by rw [mul_assoc, hpow, mul_one]

end Bicyclic

/-- The graph of the problem is two hexagons joined by a path. -/
lemma twoHex_P (n : ℕ) : Bicyclic.TwoHex (OMA.S_bicyclic_graph_maximal_energy.P n) := by
  intro i j
  rw [OMA.S_bicyclic_graph_maximal_energy.P, SimpleGraph.fromRel_adj,
    OMA.S_bicyclic_graph_maximal_energy.rel, OMA.S_bicyclic_graph_maximal_energy.rel, Ne,
    Fin.ext_iff]

theorem OMA.solution : OMA.R_bicyclic_graph_maximal_energy_R1.H3 := by
  intro n hn he G _ _ hconn hcard ⟨u, v, c, d, e, hc, _, hco, hdo, hec, hed⟩ x hx
  rw [Bicyclic.norm_charpoly_eq, Bicyclic.norm_charpoly_eq]
  exact Bicyclic.main_ineq hn he G (OMA.S_bicyclic_graph_maximal_energy.P n)
    (twoHex_P n) hconn hcard c d e hc hco hdo hec hed hx
