import Mathlib

/-!
# Which bicyclic graph has the largest energy?

Source: https://arxiv.org/abs/1101.0058
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_bicyclic_graph_maximal_energy

/-- The energy of a graph: the sum of the absolute values of the eigenvalues of its adjacency matrix,
with multiplicity (the roots of its characteristic polynomial, which splits over `ℝ` since the matrix
is real symmetric). -/
noncomputable def energy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ((G.adjMatrix ℝ).charpoly.roots.map fun x => |x|).sum

/-- The edges of `P_n^{6,6}` on the vertices `0, …, n - 1`: the 6-cycles `0, …, 5` and `6, …, 11`, the
path `12, …, n - 1`, and the edges `0 - 12` and `6 - (n - 1)` (for `n = 13` both join the vertex 12). -/
def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = n - 1)

/-- The graph `P_n^{6,6}`. -/
def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)

/-- For `n = 14` and every `n ≥ 16`, every connected simple graph with `n` vertices and `n + 1` edges has
energy at most that of `P_n^{6,6}`, with equality only for graphs isomorphic to `P_n^{6,6}`. -/
theorem main : ∀ n : ℕ, (n = 14 ∨ 16 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard = n + 1 → energy G ≤ energy (P n) ∧ (energy G = energy (P n) → Nonempty (G ≃g P n)) := by
  sorry

end OMA.S_bicyclic_graph_maximal_energy
