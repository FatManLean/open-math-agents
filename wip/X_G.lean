import X_F
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- inner product of spinor functions -/
noncomputable def ip (a b : E3 → Fin 2 → ℂ) : ℂ := ∑ σ, ∫ x, conj (a x σ) * b x σ

lemma ip_self (a : E3 → Fin 2 → ℂ) : ip a a = ((∑ σ, ∫ x, ‖a x σ‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ip_conj (a b : E3 → Fin 2 → ℂ) : conj (ip a b) = ip b a := by
  unfold ip
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj]; ring

/-! ### Change of basis in the span of the orbitals -/

variable {N : ℕ}

noncomputable def rφ (U : Fin N → Fin N → ℂ) (φ : Fin N → E3 → Fin 2 → ℂ) : Fin N → E3 → Fin 2 → ℂ :=
  fun i x σ => ∑ j, U i j * φ j x σ
noncomputable def rg (U : Fin N → Fin N → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
  fun i σ α x => ∑ j, U i j * g j σ α x

lemma h1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero', fun _ => MemLp.zero', ?_⟩
  intro ψ _ _ α
  simp

lemma h1_add {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (h' : IsH1 f' g') :
    IsH1 (fun x => f x + f' x) (fun α x => g α x + g' α x) := by
  have := h1_sub h (h1_smul h' (-1))
  have e1 : (fun x => f x + f' x) = fun x => f x - -1 * f' x := by funext x; ring
  have e2 : (fun α x => g α x + g' α x) = fun α x => g α x - -1 * g' α x := by funext α x; ring
  rw [e1, e2]; exact this

lemma h1_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} {g : ι → Fin 3 → E3 → ℂ} (h : ∀ i, IsH1 (f i) (g i)) :
    IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h1_add (h a) ih

lemma rot_fam {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (U : Fin N → Fin N → ℂ) :
    Fam (rφ U φ) (rg U g) := fun i σ => h1_sum Finset.univ fun j => h1_smul (h j σ) (U i j)

lemma rot_sum {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) (a b : Fin N → ℂ) :
    ∑ i, (∑ j, U i j * a j) * conj (∑ k, U i k * b k) = ∑ j, a j * conj (b j) := by
  have e : ∀ i, (∑ j, U i j * a j) * conj (∑ k, U i k * b k) = ∑ j, ∑ k, (U i j * conj (U i k)) * (a j * conj (b k)) := by
    intro i
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hU, ite_mul, one_mul, zero_mul]
  simp

lemma rot_sq {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) (a : Fin N → ℂ) :
    ∑ i, ‖∑ j, U i j * a j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have h := rot_sum hU a a
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma rot_dm {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) (σ : Fin 2) (y : E3) (τ : Fin 2) :
    densityMatrix (rφ U φ) x σ y τ = densityMatrix φ x σ y τ :=
  rot_sum hU (fun j => φ j x σ) fun j => φ j y τ

lemma rot_density {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) : density (rφ U φ) x = density φ x := by
  unfold density
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ‖φ i x σ‖ ^ 2)]
  exact Finset.sum_congr rfl fun σ _ => rot_sq hU fun j => φ j x σ

theorem rot_energy {U : Fin N → Fin N → ℂ} (hU : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0)
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ) :
    hfEnergy Z (rφ U φ) (rg U g) = hfEnergy Z φ g := by
  have hr := rot_fam h U
  rw [energy_eq hr, energy_eq h]
  have hD : DD (rφ U φ) = DD φ := by
    unfold DD
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold WW
    simp only [rot_dm hU, rot_density hU]
  have hT : TT (rg U g) = TT g := by
    unfold TT kin
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ∑ α, ∫ x, ‖g i σ α x‖ ^ 2)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i α => ∫ x, ‖g i σ α x‖ ^ 2)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← integral_finsetSum _ fun i _ => sq_int ((hr i σ).2.1 α), ← integral_finsetSum _ fun i _ => sq_int ((h i σ).2.1 α)]
    exact integral_congr_ae (Eventually.of_forall fun x => rot_sq hU fun j => g j σ α x)
  have hA : AA (rφ U φ) = AA φ := by
    unfold AA
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i σ => ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_finsetSum _ fun i _ => nuc_int (hr i σ), ← integral_finsetSum _ fun i _ => nuc_int (h i σ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.sum_div]
    congr 1
    exact rot_sq hU fun j => φ j x σ
  rw [hD, hT, hA]

lemma ip_rot {φ φ' : Fin N → E3 → Fin 2 → ℂ} (h : ∀ i σ, MemLp (fun x => φ i x σ) 2) (h' : ∀ i σ, MemLp (fun x => φ' i x σ) 2)
    (U V : Fin N → Fin N → ℂ) (i k : Fin N) :
    ip (rφ U φ i) (rφ V φ' k) = ∑ j, ∑ l, conj (U i j) * V k l * ip (φ j) (φ' l) := by
  unfold ip rφ
  have e : ∀ σ, ∫ x, conj (∑ j, U i j * φ j x σ) * ∑ l, V k l * φ' l x σ =
      ∑ j, ∑ l, conj (U i j) * V k l * ∫ x, conj (φ j x σ) * φ' l x σ := by
    intro σ
    have e1 : ∀ x, conj (∑ j, U i j * φ j x σ) * ∑ l, V k l * φ' l x σ =
        ∑ j, ∑ l, conj (U i j) * V k l * (conj (φ j x σ) * φ' l x σ) := by
      intro x
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    have ii : ∀ j l, Integrable fun x => conj (U i j) * V k l * (conj (φ j x σ) * φ' l x σ) := fun j l =>
      (mul_int (h j σ) (h' l σ)).const_mul _
    simp only [e1]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => ii j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => ii j l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- diagonalising the Gram matrix -/
theorem diagonalise (φ : Fin N → E3 → Fin 2 → ℂ) (h : ∀ i σ, MemLp (fun x => φ i x σ) 2) :
    ∃ U : Fin N → Fin N → ℂ, (∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0) ∧
      (∀ i k, ∑ j, conj (U i j) * U k j = if i = k then 1 else 0) ∧
      ∀ i k, i ≠ k → ip (rφ U φ i) (rφ U φ k) = 0 := by
  classical
  let G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ip (φ i) (φ j)
  have hG : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact ip_conj _ _
  let V := hG.eigenvectorUnitary
  have d := hG.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at d
  have v1 : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.coe_mul_star_self V
  have v2 : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.coe_star_mul_self V
  refine ⟨fun i j => (V : Matrix (Fin N) (Fin N) ℂ) j i, fun j k => ?_, fun i k => ?_, fun i k hik => ?_⟩
  · have := congrFun (congrFun v1 j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · have := congrFun (congrFun v2 i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · rw [ip_rot h h]
    have := congrFun (congrFun d i) k
    rw [Matrix.diagonal_apply_ne _ hik, Matrix.mul_apply] at this
    rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, Matrix.star_apply, Matrix.of_apply]
    show _ = conj _ * _ * _
    ring
end HE
#print axioms HE.rot_energy
#print axioms HE.diagonalise
