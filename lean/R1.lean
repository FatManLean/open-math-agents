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

/-!
# Which bicyclic graph has the largest energy? Reduction R1

Splits the Gutman-Vidovic conjecture by the parity of the cycles of `G`:

* `H1` bipartite graphs (published: Li-Zhang 2007; Huo-Ji-Li-Shi, arXiv:1101.0058);
* `H2` exactly one odd cycle (published: Ji-Li, MATCH 68 (2012) 741-762);
* `H3` two different odd cycles, `n` even;
* `H4` two different odd cycles, `n` odd.

This file proves the analytic step for `H3`: if `|χ_G(ix)| < |χ_K(ix)|` for every `x > 0`, then `G` has
smaller energy than `K` (Coulson comparison, `energy_lt`). So `H3` is a pointwise inequality between
characteristic polynomials, with no eigenvalues and no integrals.
-/

namespace OMA.R_bicyclic_graph_maximal_energy_R1

open OMA.S_bicyclic_graph_maximal_energy
open Filter Topology

/-- The function `y (log (y² + a²) - log y²) + 2 a arctan (y / a)` has derivative
`log (x² + a²) - log x²`. -/
private lemma psi_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
      + 2 * a * Real.arctan (y / a)) (Real.log (x ^ 2 + a ^ 2) - Real.log (x ^ 2)) x := by
  have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
  have h1' : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 := (hasDerivAt_id' x).mul ((h1.log hpos.ne').sub (h1'.log hx2.ne'))
  have h3 := (((hasDerivAt_id' x).div_const a).arctan).const_mul (2 * a)
  refine (h2.add h3).congr_deriv ?_
  simp only [Pi.sub_apply]
  generalize Real.log (x ^ 2 + a ^ 2) = L1
  generalize Real.log (x ^ 2) = L2
  by_cases ha : a = 0
  · subst ha
    simp
  · have hx0 : x ≠ 0 := hx.ne'
    have hs : x ^ 2 + a ^ 2 ≠ 0 := hpos.ne'
    have e1 : 2 * a * (1 / (1 + (x / a) ^ 2) * (1 / a)) = 2 * a ^ 2 / (x ^ 2 + a ^ 2) := by
      have hd : 1 + (x / a) ^ 2 = (x ^ 2 + a ^ 2) / a ^ 2 := by
        field_simp
        ring
      rw [hd]
      field_simp
    have e2 : x * (2 * x / (x ^ 2 + a ^ 2) - 2 * x / x ^ 2)
        = 2 * x ^ 2 / (x ^ 2 + a ^ 2) - 2 := by
      field_simp
    have e3 : 2 * x ^ 2 / (x ^ 2 + a ^ 2) + 2 * a ^ 2 / (x ^ 2 + a ^ 2) = 2 := by
      rw [← add_div, div_eq_iff hs]
      ring
    rw [e1, e2]
    linarith

private lemma psi_zero (a : ℝ) : Tendsto (fun y : ℝ => y * (Real.log (y ^ 2 + a ^ 2)
    - Real.log (y ^ 2)) + 2 * a * Real.arctan (y / a)) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have h1 : Tendsto (fun x : ℝ => x * Real.log (x ^ 2 + a ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => x * Real.log (x ^ 2 + a ^ 2)) 0 := by
        apply ContinuousAt.mul continuousAt_id
        apply ContinuousAt.log (by fun_prop)
        positivity
      have := hc.tendsto
      simp only [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => 2 * (x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).const_mul 2
      simp only [zero_mul, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun x : ℝ => 2 * a * Real.arctan (x / a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => 2 * a * Real.arctan (x / a)) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_div, Real.arctan_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := (h1.sub h2).add h3
    simp only [sub_zero, add_zero] at h4
    refine h4.congr fun x => ?_
    simp only [Real.log_pow]
    push_cast
    ring

private lemma psi_top (a : ℝ) : Tendsto (fun y : ℝ => y * (Real.log (y ^ 2 + a ^ 2)
    - Real.log (y ^ 2)) + 2 * a * Real.arctan (y / a)) atTop (𝓝 (Real.pi * |a|)) := by
  have h1 : Tendsto (fun x : ℝ => x * (Real.log (x ^ 2 + a ^ 2) - Real.log (x ^ 2)))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => a ^ 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [eventually_gt_atTop 0] with x hx
      apply mul_nonneg hx.le
      rw [sub_nonneg]
      apply Real.log_le_log (by positivity)
      nlinarith [sq_nonneg a]
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hx2 : 0 < x ^ 2 := by positivity
      rw [← Real.log_div (by positivity) hx2.ne']
      have h := Real.log_le_sub_one_of_pos (show 0 < (x ^ 2 + a ^ 2) / x ^ 2 by positivity)
      calc x * Real.log ((x ^ 2 + a ^ 2) / x ^ 2)
          ≤ x * ((x ^ 2 + a ^ 2) / x ^ 2 - 1) := mul_le_mul_of_nonneg_left h hx.le
        _ = a ^ 2 / x := by field_simp; ring
  have h2 : Tendsto (fun x : ℝ => 2 * a * Real.arctan (x / a)) atTop (𝓝 (Real.pi * |a|)) := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have h : Tendsto (fun x : ℝ => x / a) atTop atBot :=
        tendsto_id.atTop_div_const_of_neg ha
      have h' := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1.comp h).const_mul (2 * a)
      have e : 2 * a * -(Real.pi / 2) = Real.pi * |a| := by
        rw [abs_of_neg ha]
        ring
      rw [e] at h'
      exact h'
    · subst ha
      simp
    · have h : Tendsto (fun x : ℝ => x / a) atTop atTop :=
        tendsto_id.atTop_div_const ha
      have h' := ((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.comp h).const_mul (2 * a)
      have e : 2 * a * (Real.pi / 2) = Real.pi * |a| := by
        rw [abs_of_pos ha]
        ring
      rw [e] at h'
      exact h'
  have h := h1.add h2
  rw [zero_add] at h
  exact h

private lemma prod_pos' (s : Multiset ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (s.map fun a => x ^ 2 + a ^ 2).prod := by
  apply Multiset.prod_pos
  intro b hb
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hb
  positivity

private lemma sum_deriv (s : Multiset ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (s.map fun a => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
      + 2 * a * Real.arctan (y / a)).sum)
      (Real.log (s.map fun a => x ^ 2 + a ^ 2).prod
        - (Multiset.card s : ℝ) * Real.log (x ^ 2)) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((psi_deriv a hx).add ih).congr_deriv ?_
    rw [Real.log_mul (by positivity) (prod_pos' s hx).ne']
    push_cast
    ring

private lemma sum_zero (s : Multiset ℝ) :
    Tendsto (fun y : ℝ => (s.map fun a => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
      + 2 * a * Real.arctan (y / a)).sum) (𝓝[>] 0) (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h := (psi_zero a).add ih
    rw [add_zero] at h
    exact h

private lemma sum_top (s : Multiset ℝ) :
    Tendsto (fun y : ℝ => (s.map fun a => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
      + 2 * a * Real.arctan (y / a)).sum) atTop (𝓝 (Real.pi * (s.map fun a => |a|).sum)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h := (psi_top a).add ih
    rw [← mul_add] at h
    exact h

/-- Coulson comparison for real spectra: a pointwise product inequality gives the inequality between
the sums of absolute values. -/
private lemma sum_abs_lt (s t : Multiset ℝ) (hc : Multiset.card s = Multiset.card t)
    (h : ∀ x : ℝ, 0 < x →
      (s.map fun a => x ^ 2 + a ^ 2).prod < (t.map fun a => x ^ 2 + a ^ 2).prod) :
    (s.map fun a => |a|).sum < (t.map fun a => |a|).sum := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun y : ℝ =>
      (t.map fun a => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
        + 2 * a * Real.arctan (y / a)).sum
      - (s.map fun a => y * (Real.log (y ^ 2 + a ^ 2) - Real.log (y ^ 2))
        + 2 * a * Real.arctan (y / a)).sum := ⟨_, rfl⟩
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt H (Real.log (t.map fun a => x ^ 2 + a ^ 2).prod
      - Real.log (s.map fun a => x ^ 2 + a ^ 2).prod) x := by
    intro x hx
    rw [hH]
    refine ((sum_deriv t hx).sub (sum_deriv s hx)).congr_deriv ?_
    rw [hc]
    ring
  have hmono : StrictMonoOn H (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hd x hx).deriv]
      exact sub_pos.2 (Real.log_lt_log (prod_pos' s hx) (h x hx))
  have h0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have := (sum_zero t).sub (sum_zero s)
    rw [sub_zero] at this
    rw [hH]
    exact this
  have h1 : Tendsto H atTop (𝓝 (Real.pi * (t.map fun a => |a|).sum
      - Real.pi * (s.map fun a => |a|).sum)) := by
    rw [hH]
    exact (sum_top t).sub (sum_top s)
  have a1 : 0 ≤ H 1 := by
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact hmono.monotoneOn hx.1 (Set.mem_Ioi.2 one_pos) hx.2
  have a2 : H 1 < H 2 :=
    hmono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos) one_lt_two
  have a3 : H 2 ≤ Real.pi * (t.map fun a => |a|).sum - Real.pi * (s.map fun a => |a|).sum := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact hmono.monotoneOn (Set.mem_Ioi.2 two_pos)
      (Set.mem_Ioi.2 (lt_of_lt_of_le two_pos hx)) hx
  have a4 : Real.pi * (s.map fun a => |a|).sum < Real.pi * (t.map fun a => |a|).sum := by
    linarith
  exact lt_of_mul_lt_mul_left a4 Real.pi_pos.le

private lemma norm_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    ‖(A.charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖ ^ 2
      = (A.charpoly.roots.map fun a => x ^ 2 + a ^ 2).prod := by
  rw [hA.roots_charpoly_eq_eigenvalues, hA.charpoly_eq, Polynomial.map_prod, Polynomial.eval_prod,
    norm_prod, ← Finset.prod_pow, Multiset.map_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply] <;> ring

private lemma card_roots' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Multiset.card A.charpoly.roots = n := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp

private lemma adj_hermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm j i]

/-- If `|χ_G(ix)| < |χ_K(ix)|` for all `x > 0`, then `G` has smaller energy than `K`. -/
private lemma energy_lt {n : ℕ} (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel K.Adj]
    (h : ∀ x : ℝ, 0 < x →
      ‖((G.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖
        < ‖((K.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖) :
    energy G < energy K := by
  have hG := adj_hermitian G
  have hK := adj_hermitian K
  have key := sum_abs_lt (G.adjMatrix ℝ).charpoly.roots (K.adjMatrix ℝ).charpoly.roots
    (by rw [card_roots' _ hG, card_roots' _ hK]) (fun x hx => by
      rw [← norm_charpoly _ hG, ← norm_charpoly _ hK]
      exact pow_lt_pow_left₀ (h x hx) (norm_nonneg _) two_ne_zero)
  unfold energy
  convert key

/-- Bipartite graphs. -/
def H1 : Prop := ∀ n : ℕ, (n = 14 ∨ 16 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard = n + 1 → G.Colorable 2 →
  energy G ≤ energy (P n) ∧ (energy G = energy (P n) → Nonempty (G ≃g P n))

/-- Not bipartite, and without two different odd cycles. -/
def H2 : Prop := ∀ n : ℕ, (n = 14 ∨ 16 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard = n + 1 → ¬ G.Colorable 2 →
  (¬ ∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v) (e : Sym2 (Fin n)),
    c.IsCycle ∧ d.IsCycle ∧ Odd c.length ∧ Odd d.length ∧ e ∈ c.edges ∧ e ∉ d.edges) →
  energy G < energy (P n)

/-- Two different odd cycles, `n` even: a pointwise inequality between characteristic polynomials. -/
def H3 : Prop := ∀ n : ℕ, 14 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  [DecidableRel (P n).Adj], G.Connected → G.edgeSet.ncard = n + 1 →
  (∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v) (e : Sym2 (Fin n)),
    c.IsCycle ∧ d.IsCycle ∧ Odd c.length ∧ Odd d.length ∧ e ∈ c.edges ∧ e ∉ d.edges) →
  ∀ x : ℝ, 0 < x →
    ‖((G.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖
      < ‖(((P n).adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.I)‖

/-- Two different odd cycles, `n` odd. -/
def H4 : Prop := ∀ n : ℕ, 17 ≤ n → Odd n → ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard = n + 1 →
  (∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v) (e : Sym2 (Fin n)),
    c.IsCycle ∧ d.IsCycle ∧ Odd c.length ∧ Odd d.length ∧ e ∈ c.edges ∧ e ∉ d.edges) →
  energy G < energy (P n)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_bicyclic_graph_maximal_energy.main := by
  intro h1 h2 h3 h4 n hn G hG hE
  have key : energy G < energy (P n) →
      energy G ≤ energy (P n) ∧ (energy G = energy (P n) → Nonempty (G ≃g P n)) :=
    fun h => ⟨h.le, fun he => absurd he h.ne⟩
  by_cases hb : G.Colorable 2
  · exact h1 n hn G hG hE hb
  · by_cases ht : ∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v) (e : Sym2 (Fin n)),
        c.IsCycle ∧ d.IsCycle ∧ Odd c.length ∧ Odd d.length ∧ e ∈ c.edges ∧ e ∉ d.edges
    · rcases Nat.even_or_odd n with he | ho
      · classical
        exact key (energy_lt G (P n) (h3 n (by omega) he G hG hE ht))
      · have h17 : 17 ≤ n := by
          obtain ⟨k, hk⟩ := ho
          omega
        exact key (h4 n h17 ho G hG hE ht)
    · exact key (h2 n hn G hG hE hb ht)

end OMA.R_bicyclic_graph_maximal_energy_R1

#print axioms OMA.R_bicyclic_graph_maximal_energy_R1.main
