import X_I
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

lemma ip_zero_left {a : E3 → Fin 2 → ℂ} (h : ∀ x σ, a x σ = 0) (b : E3 → Fin 2 → ℂ) : ip a b = 0 := by
  unfold ip; simp [h]

/-- an orbital of norm zero can be removed exactly without raising the energy -/
lemma drop_zero {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) (Z : ℝ) (m : Fin N → ℝ)
    (h01 : ∀ i, m i = 1 ∨ (m i = 0 ∧ nr (φ i) = 0)) :
    hfEnergy Z (scφ m φ) (scg m g) ≤ hfEnergy Z φ g := by
  have hS := sc_fam hF m
  have ae0 : ∀ i, m i = 0 → ∀ σ, ∀ᵐ x, φ i x σ = 0 := by
    intro i hi σ
    have hn : nr (φ i) = 0 := by
      rcases h01 i with h | h
      · rw [h] at hi; exact absurd hi one_ne_zero
      · exact h.2
    have h1 : ∫ x, ‖φ i x σ‖ ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => integral_nonneg fun x => by positivity)).1 hn σ (Finset.mem_univ σ)
      exact this
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => by simp only [Pi.zero_apply]; positivity) (sq_int (hF i σ).1)).1 h1
    filter_upwards [h2] with x hx
    simpa using hx
  have aeq : ∀ i σ, ∀ᵐ x, scφ m φ i x σ = φ i x σ := by
    intro i σ
    rcases h01 i with h | h
    · refine Eventually.of_forall fun x => ?_
      unfold scφ; rw [h]; simp
    · filter_upwards [ae0 i h.1 σ] with x hx
      unfold scφ; rw [hx, mul_zero]
  have aall : ∀ᵐ x, ∀ i σ, scφ m φ i x σ = φ i x σ := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; exact aeq i
  rw [energy_eq hS, energy_eq hF]
  have hT : TT (scg m g) ≤ TT g := by
    rw [TT_sc]
    unfold TT
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ ∑ σ, kin (g i σ) := Finset.sum_nonneg fun _ _ => kin_nonneg _
    rcases h01 i with h | h <;> rw [h] <;> [skip; skip]
    · simp
    · rcases h with ⟨h, _⟩
      rw [h]; simpa using this
  have hA : AA (scφ m φ) = AA φ := by
    unfold AA
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [aeq i σ] with x hx
    rw [hx]
  have hD : DD (scφ m φ) = DD φ := by
    unfold DD
    refine integral_congr_ae ?_
    have p1 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, scφ m φ i z.1 σ = φ i z.1 σ :=
      Measure.quasiMeasurePreserving_fst.ae aall
    have p2 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, scφ m φ i z.2 σ = φ i z.2 σ :=
      Measure.quasiMeasurePreserving_snd.ae aall
    filter_upwards [p1, p2] with z h1 h2
    unfold WW density densityMatrix
    simp only [h1, h2]
  rw [hA, hD]
  linarith

/-- removing one identically vanishing orbital -/
lemma remove_one {M : ℕ} {φ : Fin (M + 1) → E3 → Fin 2 → ℂ} {g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ} {k : Fin (M + 1)}
    (hF : Fam φ g) (hk : ∀ x σ, φ k x σ = 0) (hg : ∀ σ α x, g k σ α x = 0) (Z : ℝ) :
    Fam (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) ∧
      hfEnergy Z (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) = hfEnergy Z φ g := by
  have hF' : Fam (fun i => φ (k.succAbove i)) (fun i => g (k.succAbove i)) := fun i σ => hF _ σ
  refine ⟨hF', ?_⟩
  have d : ∀ x, density (fun i => φ (k.succAbove i)) x = density φ x := by
    intro x; unfold density
    rw [Fin.sum_univ_succAbove _ k]; simp [hk]
  have dm : ∀ x σ y τ, densityMatrix (fun i => φ (k.succAbove i)) x σ y τ = densityMatrix φ x σ y τ := by
    intro x σ y τ; unfold densityMatrix
    rw [Fin.sum_univ_succAbove _ k]; simp [hk]
  rw [energy_eq hF', energy_eq hF]
  have hD : DD (fun i => φ (k.succAbove i)) = DD φ := by
    unfold DD WW; simp only [d, dm]
  have hT : TT (fun i => g (k.succAbove i)) = TT g := by
    unfold TT
    rw [Fin.sum_univ_succAbove (fun i => ∑ σ, kin (g i σ)) k]
    have : ∑ σ, kin (g k σ) = 0 := Finset.sum_eq_zero fun σ _ => by unfold kin; simp [hg]
    rw [this, zero_add]
  have hA : AA (fun i => φ (k.succAbove i)) = AA φ := by
    unfold AA
    rw [Fin.sum_univ_succAbove (fun i => ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖) k]
    have : ∑ σ, ∫ x, ‖φ k x σ‖ ^ 2 / ‖x‖ = 0 := Finset.sum_eq_zero fun σ _ => by simp [hk]
    rw [this, zero_add]
  rw [hD, hT, hA]

lemma admissible_iff (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) :
    IsAdmissible φ g ↔ Fam φ g ∧ ∀ i j, ip (φ i) (φ j) = if i = j then 1 else 0 := Iff.rfl

/-- if some orbital is empty, the energy is at least the lower bound for one electron fewer -/
theorem with_hole {M : ℕ} {Z b : ℝ} (hZ : 0 ≤ Z)
    (hb : ∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g → b ≤ hfEnergy Z φ g) :
    ∀ (n : ℕ) (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ) (S : Finset (Fin (M + 1))),
      S.card = n + 1 → Fam φ g → (∀ i ∈ S, (∀ x σ, φ i x σ = 0) ∧ ∀ σ α x, g i σ α x = 0) →
      (∀ i ∉ S, ip (φ i) (φ i) = 1) → (∀ i j, i ≠ j → ip (φ i) (φ j) = 0) → b ≤ hfEnergy Z φ g := by
  classical
  intro n
  induction n with
  | zero =>
    intro φ g S hS hF h0 h1 ho
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hS
    obtain ⟨hk, hg⟩ := h0 k (by simp)
    obtain ⟨hF', he⟩ := remove_one hF hk hg Z
    rw [← he]
    refine hb _ _ ((admissible_iff _ _).2 ⟨hF', fun i j => ?_⟩)
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact h1 _ (by simp [Fin.succAbove_ne])
    · rw [if_neg hij]
      exact ho _ _ fun h => hij (Fin.succAbove_right_injective h)
  | succ n ih =>
    intro φ g S hS hF h0 h1 ho
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k, hk⟩ := hne
    obtain ⟨hk0, hg0⟩ := h0 k hk
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h, gh, hF', hn, hort, hE⟩ := fill hF hk0 hg0 hZ hε
    refine le_trans ?_ hE
    refine ih _ _ (S.erase k) (by rw [Finset.card_erase_of_mem hk, hS]; rfl) hF' ?_ ?_ ?_
    · intro i hi
      have hik := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hik, Function.update_of_ne hik]
      exact h0 i (Finset.mem_of_mem_erase hi)
    · intro i hi
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, ip_nr, hn]; simp
      · rw [Function.update_of_ne hik]
        exact h1 i fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
    · intro i j hij
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij), ← ip_conj, hort, map_zero]
      · by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self, Function.update_of_ne hik]; exact hort i
        · rw [Function.update_of_ne hik, Function.update_of_ne hjk]; exact ho i j hij

/-- energies control the kinetic energy -/
lemma energy_lower {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) {Z : ℝ} (hZ : 1 ≤ Z)
    (h1 : ∀ i, nr (φ i) = 1) : TT g / 4 - 4 * Z ^ 2 * N ≤ hfEnergy Z φ g := by
  have hZ0 : 0 < Z := by linarith
  have hA : AA φ ≤ 1 / (16 * Z) * (4 * TT g) + N * (4 * Z) := by
    unfold AA TT
    have e : ∀ i σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ ≤ 1 / (16 * Z) * (4 * kin (g i σ)) + (∫ x, ‖φ i x σ‖ ^ 2) * (4 * Z) := by
      intro i σ
      have := (coulomb (hF i σ) 0).2 (1 / (16 * Z)) (by positivity)
      simp only [sub_zero] at this
      refine this.trans (le_of_eq ?_)
      field_simp
    calc ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖
        ≤ ∑ i, ∑ σ, (1 / (16 * Z) * (4 * kin (g i σ)) + (∫ x, ‖φ i x σ‖ ^ 2) * (4 * Z)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => e i σ
      _ = 1 / (16 * Z) * (4 * ∑ i, ∑ σ, kin (g i σ)) + (∑ i, nr (φ i)) * (4 * Z) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
      _ = _ := by simp only [h1]; simp
  rw [energy_eq hF]
  have hD := DD_nonneg φ
  have := mul_le_mul_of_nonneg_left hA hZ0.le
  have e1 : Z * (1 / (16 * Z) * (4 * TT g) + N * (4 * Z)) = TT g / 4 + 4 * Z ^ 2 * N := by field_simp
  rw [e1] at this
  linarith
end HE
#print axioms HE.with_hole
#print axioms HE.energy_lower
#print axioms HE.drop_zero
