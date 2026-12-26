import Z_M
open MeasureTheory Set Filter Topology

namespace HR

/-! ### a value function that is smooth on cells bounds a running cost from below -/

theorem val_cell {a b : ℝ} (hab : a ≤ b) {V V' c : ℝ → ℝ} (hV : ContinuousOn V (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt V (V' r) r)
    (ic : IntegrableOn c (Icc a b)) (h : ∀ r ∈ Ioo a b, 0 ≤ c r + V' r) : V a - V b ≤ ∫ r in a..b, c r := by
  have k := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun r => -V r) (g' := fun r => -V' r) (φ := c) hab hV.neg
    (fun r hr => ((hd r hr).neg).hasDerivWithinAt) ic (fun r hr => by linarith [h r hr])
  linarith

/-- many cells; at the boundaries the value function may only jump upwards -/
theorem val_chain {n : ℕ} {ρ : ℕ → ℝ} (mρ : ∀ k < n, ρ k ≤ ρ (k + 1)) {V V' : ℕ → ℝ → ℝ} {c : ℝ → ℝ}
    (hV : ∀ k < n, ContinuousOn (V k) (Icc (ρ k) (ρ (k + 1)))) (hd : ∀ k < n, ∀ r ∈ Ioo (ρ k) (ρ (k + 1)), HasDerivAt (V k) (V' k r) r)
    (ic : IntegrableOn c (Icc (ρ 0) (ρ n))) (h : ∀ k < n, ∀ r ∈ Ioo (ρ k) (ρ (k + 1)), 0 ≤ c r + V' k r)
    (jump : ∀ k, k + 1 < n → V k (ρ (k + 1)) ≤ V (k + 1) (ρ (k + 1))) :
    ∀ m, m < n → V 0 (ρ 0) - V m (ρ (m + 1)) ≤ ∫ r in (ρ 0)..(ρ (m + 1)), c r := by
  have mono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mρ j (by omega))
  have cell : ∀ m, m < n → V m (ρ m) - V m (ρ (m + 1)) ≤ ∫ r in (ρ m)..(ρ (m + 1)), c r := by
    intro m hm
    have sub : Icc (ρ m) (ρ (m + 1)) ⊆ Icc (ρ 0) (ρ n) := Icc_subset_Icc (mono 0 m (by omega) (by omega)) (mono (m + 1) n (by omega) le_rfl)
    exact val_cell (mρ m hm) (hV m hm) (hd m hm) (ic.mono_set sub) (h m hm)
  have ii : ∀ i j, i ≤ j → j ≤ n → IntervalIntegrable c volume (ρ i) (ρ j) := by
    intro i j hij hj
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (mono i j hij hj)]
    exact ic.mono_set (Icc_subset_Icc (mono 0 i (by omega) (by omega)) (mono j n hj le_rfl))
  intro m
  induction m with
  | zero => intro hm; exact cell 0 hm
  | succ m ih =>
    intro hm
    have h1 := ih (by omega); have h2 := cell (m + 1) hm; have h3 := jump m hm
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (m + 1) (by omega) (by omega)) (ii (m + 1) (m + 1 + 1) (by omega) (by omega))]
    linarith

end HR

#print axioms HR.val_chain
