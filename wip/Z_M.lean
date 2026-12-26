import Mathlib

/-! Riccati certificates: a differential matrix inequality bounds a quadratic running cost from below. -/

open MeasureTheory Set

namespace HR

variable {ι : Type*} [Fintype ι]

/-- the quadratic form of a matrix -/
def qf (S : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, S i j * x i * x j

lemma qf_deriv {X dX : ℝ → ι → ℝ} {S dS : ℝ → ι → ι → ℝ} {r : ℝ} (hX : ∀ i, HasDerivAt (fun r => X r i) (dX r i) r)
    (hS : ∀ i j, HasDerivAt (fun r => S r i j) (dS r i j) r) :
    HasDerivAt (fun r => qf (S r) (X r)) (qf (dS r) (X r) + ∑ i, ∑ j, S r i j * (dX r i * X r j + X r i * dX r j)) r := by
  have h : HasDerivAt (fun r => ∑ i, ∑ j, S r i j * X r i * X r j)
      (∑ i, ∑ j, ((dS r i j * X r i + S r i j * dX r i) * X r j + S r i j * X r i * dX r j)) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ((hS i j).mul (hX i)).mul (hX j)
  refine h.congr_deriv ?_
  simp only [qf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- one cell -/
theorem ric_cell {a b : ℝ} (hab : a ≤ b) {X dX : ℝ → ι → ℝ} {S dS : ℝ → ι → ι → ℝ} {c : ℝ → ℝ}
    (hX : ∀ r ∈ Icc a b, ∀ i, HasDerivAt (fun r => X r i) (dX r i) r)
    (hS : ∀ r ∈ Icc a b, ∀ i j, HasDerivAt (fun r => S r i j) (dS r i j) r)
    (ic : IntegrableOn c (Icc a b))
    (h : ∀ r ∈ Ioo a b, 0 ≤ c r + (qf (dS r) (X r) + ∑ i, ∑ j, S r i j * (dX r i * X r j + X r i * dX r j))) :
    qf (S a) (X a) - qf (S b) (X b) ≤ ∫ r in a..b, c r := by
  have k := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun r => -qf (S r) (X r))
    (g' := fun r => -(qf (dS r) (X r) + ∑ i, ∑ j, S r i j * (dX r i * X r j + X r i * dX r j))) (φ := c) hab
    (fun r hr => ((qf_deriv (hX r hr) (hS r hr)).neg).continuousAt.continuousWithinAt)
    (fun r hr => ((qf_deriv (hX r (Ioo_subset_Icc_self hr)) (hS r (Ioo_subset_Icc_self hr))).neg).hasDerivWithinAt)
    ic (fun r hr => by linarith [h r hr])
  linarith

/-- many cells -/
theorem ric_chain {n : ℕ} {ρ : ℕ → ℝ} (mρ : ∀ k < n, ρ k ≤ ρ (k + 1)) {X dX : ℝ → ι → ℝ} {S dS : ℕ → ℝ → ι → ι → ℝ} {c : ℝ → ℝ}
    (hX : ∀ r ∈ Icc (ρ 0) (ρ n), ∀ i, HasDerivAt (fun r => X r i) (dX r i) r)
    (hS : ∀ k < n, ∀ r ∈ Icc (ρ k) (ρ (k + 1)), ∀ i j, HasDerivAt (fun r => S k r i j) (dS k r i j) r)
    (ic : IntegrableOn c (Icc (ρ 0) (ρ n)))
    (h : ∀ k < n, ∀ r ∈ Ioo (ρ k) (ρ (k + 1)), 0 ≤ c r + (qf (dS k r) (X r) + ∑ i, ∑ j, S k r i j * (dX r i * X r j + X r i * dX r j)))
    (jump : ∀ k, k + 1 < n → ∀ x, qf (S k (ρ (k + 1))) x ≤ qf (S (k + 1) (ρ (k + 1))) x) :
    ∀ m, m < n → qf (S 0 (ρ 0)) (X (ρ 0)) - qf (S m (ρ (m + 1))) (X (ρ (m + 1))) ≤ ∫ r in (ρ 0)..(ρ (m + 1)), c r := by
  have mono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mρ j (by omega))
  have cell : ∀ m, m < n → qf (S m (ρ m)) (X (ρ m)) - qf (S m (ρ (m + 1))) (X (ρ (m + 1))) ≤ ∫ r in (ρ m)..(ρ (m + 1)), c r := by
    intro m hm
    have sub : Icc (ρ m) (ρ (m + 1)) ⊆ Icc (ρ 0) (ρ n) := Icc_subset_Icc (mono 0 m (by omega) (by omega)) (mono (m + 1) n (by omega) le_rfl)
    exact ric_cell (mρ m hm) (fun r hr => hX r (sub hr)) (hS m hm) (ic.mono_set sub) (h m hm)
  have ii : ∀ i j, i ≤ j → j ≤ n → IntervalIntegrable c volume (ρ i) (ρ j) := by
    intro i j hij hj
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (mono i j hij hj)]
    exact ic.mono_set (Icc_subset_Icc (mono 0 i (by omega) (by omega)) (mono j n hj le_rfl))
  intro m
  induction m with
  | zero => intro hm; exact cell 0 hm
  | succ m ih =>
    intro hm
    have h1 := ih (by omega); have h2 := cell (m + 1) hm; have h3 := jump m hm (X (ρ (m + 1)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (m + 1) (by omega) (by omega)) (ii (m + 1) (m + 1 + 1) (by omega) (by omega))]
    linarith

/-- the pointwise inequality from the Riccati matrix inequality: control `p` enters the states `e c` -/
theorem ric_point {κ : Type*} [Fintype κ] {S dS A M : ι → ι → ℝ} (sS : ∀ i j, S i j = S j i) (B : κ → ι → ℝ) {k : ℝ} (hk : 0 < k)
    {x dx : ι → ℝ} {p : κ → ℝ} (hd : ∀ i, dx i = ∑ j, A i j * x j + ∑ c, B c i * p c)
    (h : ∑ c, (∑ i, ∑ j, B c i * S i j * x j) ^ 2 ≤ k * (qf M x + qf dS x + 2 * ∑ i, ∑ j, S i j * x i * ∑ l, A j l * x l)) :
    0 ≤ k * ∑ c, p c ^ 2 + qf M x + (qf dS x + ∑ i, ∑ j, S i j * (dx i * x j + x i * dx j)) := by
  have e1 : ∑ i, ∑ j, S i j * (dx i * x j + x i * dx j) = 2 * ∑ i, ∑ j, S i j * x i * dx j := by
    simp only [mul_add, Finset.sum_add_distrib, two_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sS j i]; ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, S i j * x i * dx j = ∑ i, ∑ j, S i j * x i * (∑ l, A j l * x l) + ∑ c, p c * (∑ i, ∑ j, B c i * S i j * x j) := by
    simp only [hd, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    have : ∀ j : ι, ∑ i, ∑ c, S i j * x i * (B c j * p c) = ∑ c, ∑ i, p c * (B c j * S j i * x i) := fun j => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [sS j i]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
  have e3 : 0 ≤ ∑ c, (k * p c + ∑ i, ∑ j, B c i * S i j * x j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e4 : ∑ c, (k * p c + ∑ i, ∑ j, B c i * S i j * x j) ^ 2 =
      k * (k * ∑ c, p c ^ 2) + 2 * k * ∑ c, p c * (∑ i, ∑ j, B c i * S i j * x j) + ∑ c, (∑ i, ∑ j, B c i * S i j * x j) ^ 2 := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset κ)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e1, e2]
  have : 0 ≤ k * (k * ∑ c, p c ^ 2 + qf M x + (qf dS x + 2 * (∑ i, ∑ j, S i j * x i * (∑ l, A j l * x l) + ∑ c, p c * (∑ i, ∑ j, B c i * S i j * x j)))) := by
    nlinarith [e3, e4, h]
  exact nonneg_of_mul_nonneg_right this hk

end HR

#print axioms HR.ric_chain
#print axioms HR.ric_point
