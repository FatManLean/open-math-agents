import Y_B
open Finset
open scoped ComplexConjugate

namespace HR
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- the coupling of `g` to its complement -/
noncomputable def off {κ : Type} [Fintype κ] (O : SF V) (G : V →ₗ[ℂ] V) (ε : κ → ℝ) (f : κ → V) : ℝ :=
  ∑ k, ε k * (2 * (O (G (f k)) (f k - G (f k))).re)
/-- the exchange coupling `X(PδP, QδQ)` -/
noncomputable def xpq {κ : Type} [Fintype κ] (W : QF V) (P : V →ₗ[ℂ] V) (ε : κ → ℝ) (f : κ → V) : ℝ :=
  ∑ l, ε l * ∑ k, ε k * (W (P (f k)) (f l - P (f l)) (f l - P (f l)) (P (f k))).re

/-- the form `∑ |p_a⟩⟨p_a|` over the core -/
noncomputable def coreF (S : SF V) (p : ι → V) (core : ι → Prop) [DecidablePred core] : SF V :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => ∑ a ∈ Finset.univ.filter core, conj (S (p a) x) * S (p a) y)
    (fun a b c => by simp only [map_add, add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp only [map_smul, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc])
    (fun a b c => by simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun r a b => by simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
lemma coreF_self (S : SF V) (p : ι → V) (core : ι → Prop) [DecidablePred core] (x : V) :
    (coreF S p core x x).re = ∑ a ∈ Finset.univ.filter core, ‖S (p a) x‖ ^ 2 := by
  show (∑ a ∈ Finset.univ.filter core, conj (S (p a) x) * S (p a) x).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- the exchange form of one function -/
noncomputable def exF (W : QF V) (q : V) : SF V :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => W a q q b)
    (fun a b c => by rw [map_add]; rfl) (fun r a b => by rw [LinearMap.map_smulₛₗ]; rfl)
    (fun a b c => map_add _ _ _) (fun r a b => map_smul _ _ _)
lemma exF_apply (W : QF V) (q a b : V) : exF W q a b = W a q q b := rfl

section
variable {S h : SF V} {W : QF V} {p : ι → V} {core : ι → Prop} [DecidablePred core] (T : Setup S h W p core) {v : V} (hv : Val p core v)
include T hv

lemma v_unit : S v v = 1 := by
  obtain ⟨c, _, c1, rfl⟩ := hv
  rw [S_comb_self T, c1]; simp
lemma P_v : Pm S p v = v := by
  obtain ⟨c, _, _, rfl⟩ := hv
  rw [Pm_apply, pr_comb T]
lemma core_v {a : ι} (ha : core a) : S (p a) v = 0 := by
  obtain ⟨c, c0, _, rfl⟩ := hv
  rw [S_comb T, c0 a ha]
lemma G_v : Gm S p v v = 0 := by
  rw [Gm_apply, ← Pm_apply, P_v T hv, v_unit T hv, one_smul, sub_self]
lemma P_P (x : V) : Pm S p (Pm S p x) = Pm S p x := by
  rw [Pm_apply S p (Pm S p x)]
  unfold pr
  have : ∀ a, S (p a) (Pm S p x) = S (p a) x := fun a => by rw [Pm_apply, S_e_pr T.op]
  simp only [this]; rw [Pm_apply]; rfl
lemma v_P (x : V) : S v (Pm S p x) = S v x := by
  obtain ⟨c, _, _, rfl⟩ := hv
  rw [S_comb' T, S_comb' T]
  exact Finset.sum_congr rfl fun a _ => by rw [Pm_apply, S_e_pr T.op]
lemma G_def (x : V) : Gm S p v x = Pm S p x - S v x • v := by rw [Gm_apply, Pm_apply]
lemma G_P (x : V) : Gm S p v (Pm S p x) = Gm S p v x := by
  rw [G_def T hv, G_def T hv, P_P T hv, v_P T hv]
lemma P_G (x : V) : Pm S p (Gm S p v x) = Gm S p v x := by
  rw [G_def T hv, map_sub, map_smul, P_P T hv, P_v T hv]
lemma v_G (x : V) : S v (Gm S p v x) = 0 := by
  rw [G_def T hv, map_sub, map_smul, v_P T hv, v_unit T hv]; simp
lemma G_G (x : V) : Gm S p v (Gm S p v x) = Gm S p v x := by
  rw [G_def T hv (Gm S p v x), P_G T hv, v_G T hv, zero_smul, sub_zero]
lemma P_p (a : ι) : Pm S p (p a) = p a := by
  rw [Pm_apply]; unfold pr; simp [T.op]
lemma G_p (a : ι) : Gm S p v (p a) = p a - S v (p a) • v := by rw [G_def T hv, P_p T hv]
lemma sum_v : ∑ a, S (p a) v • p a = v := by
  have := P_v T hv; rw [Pm_apply] at this; exact this
lemma sum_v_sq : ∑ a, ‖S v (p a)‖ ^ 2 = 1 := by
  obtain ⟨c, _, c1, rfl⟩ := hv
  rw [← c1]
  exact Finset.sum_congr rfl fun a _ => by rw [← T.hS.symm, S_comb T, RCLike.norm_conj]

/-- a sum over the reference orbitals that vanishes because `G v = 0` -/
lemma cross0 (B : SF V) : ∑ a, B (Gm S p v (p a)) (p a - Gm S p v (p a)) = 0 := by
  have e1 : ∀ a, B (Gm S p v (p a)) (p a - Gm S p v (p a)) = conj (S (p a) v) * B (Gm S p v (p a)) v := fun a => by
    rw [G_p T hv, sub_sub_cancel, map_smul, smul_eq_mul, T.hS.symm]
  simp only [e1]
  have e0 : Gm S p v v = ∑ a, S (p a) v • Gm S p v (p a) := by
    have := congrArg (Gm S p v) (sum_v T hv)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  have e2 : B (Gm S p v v) v = ∑ a, conj (S (p a) v) * B (Gm S p v (p a)) v := by
    rw [e0, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  rw [← e2, G_v T hv, map_zero, LinearMap.zero_apply]

lemma self1 (B : SF V) : ∑ a, B (p a - Gm S p v (p a)) (p a - Gm S p v (p a)) = B v v := by
  have e1 : ∀ a, B (p a - Gm S p v (p a)) (p a - Gm S p v (p a)) = ((‖S v (p a)‖ ^ 2 : ℝ) : ℂ) * B v v := fun a => by
    rw [G_p T hv, sub_sub_cancel, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e1]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_v_sq T hv]; simp

/-- expansion of a hermitian form along `x = G x + (x - G x)` -/
lemma split (B : SF V) (hB : Herm B) (x : V) :
    (B x x).re = (B (Gm S p v x) (Gm S p v x)).re + 2 * (B (Gm S p v x) (x - Gm S p v x)).re +
      (B (x - Gm S p v x) (x - Gm S p v x)).re := by
  set g := Gm S p v x
  have e : B x x = B g g + B g (x - g) + B (x - g) g + B (x - g) (x - g) := by
    have : x = g + (x - g) := by abel
    conv_lhs => rw [this]
    rw [map_add B, LinearMap.add_apply, map_add, map_add]; ring
  have s : (B (x - g) g).re = (B g (x - g)).re := by rw [← hB.symm, Complex.conj_re]
  rw [e]; simp only [Complex.add_re]; rw [s]; ring

/-- trace of a hermitian form over the reference projection -/
lemma ref_trace (B : SF V) (hB : Herm B) :
    ∑ a, (B (p a) (p a)).re - (B v v).re = ∑ a, (B (Gm S p v (p a)) (Gm S p v (p a))).re := by
  have e1 : ∑ a, (B (p a) (p a)).re = ∑ a, (B (Gm S p v (p a)) (Gm S p v (p a))).re +
      2 * (∑ a, B (Gm S p v (p a)) (p a - Gm S p v (p a))).re + (∑ a, B (p a - Gm S p v (p a)) (p a - Gm S p v (p a))).re := by
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => split T hv B hB (p a)
  rw [e1, cross0 T hv, self1 T hv]; simp
end

/-- the difference `δ = γ - g` as a signed family -/
noncomputable def εδ : m ⊕ (ι ⊕ Unit) → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => 1)
def fδ (φ : m → V) (p : ι → V) (v : V) : m ⊕ (ι ⊕ Unit) → V := Sum.elim φ (Sum.elim p fun _ => v)

section main
variable {S h : SF V} {W : QF V} {p : ι → V} {core : ι → Prop} [DecidablePred core] (T : Setup S h W p core) {v : V} (hv : Val p core v)
  {φ : m → V} (hφ : ∀ i j, S (φ i) (φ j) = if i = j then 1 else 0)
include T hv

lemma tro_δ (B : SF V) (hB : Herm B) : tro B (εδ (m := m) (ι := ι)) (fδ φ p v) =
    ∑ i, (B (φ i) (φ i)).re - ∑ a, (B (Gm S p v (p a)) (Gm S p v (p a))).re := by
  rw [← ref_trace T hv B hB]
  unfold tro εδ fδ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, Finset.univ_unique, Finset.sum_singleton]
  ring

lemma off_δ (O : SF V) : off O (Gm S p v) (εδ (m := m) (ι := ι)) (fδ φ p v) =
    ∑ i, 2 * (O (Gm S p v (φ i)) (φ i - Gm S p v (φ i))).re := by
  unfold off εδ fδ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, Finset.univ_unique, Finset.sum_singleton]
  rw [G_v T hv, map_zero, LinearMap.zero_apply, ← Finset.mul_sum (f := fun a => (O (Gm S p v (p a)) (p a - Gm S p v (p a))).re),
    ← Complex.re_sum, cross0 T hv]
  simp

include hφ in
lemma csq_δ (C : SF V) (hC : Herm C) : csq S C (εδ (m := m) (ι := ι)) (fδ φ p v) =
    ∑ i, ((C (φ i - Gm S p v (φ i)) (φ i - Gm S p v (φ i))).re - (C (Gm S p v (φ i)) (Gm S p v (φ i))).re) +
      ∑ a, (C (Gm S p v (p a)) (Gm S p v (p a))).re := by
  -- `csq = ∑ ε_k C(f_k, Δ f_k)` with `Δ = γ - g`
  have form : ∀ x : V, ∑ l, (εδ (m := m) (ι := ι) l : ℂ) * (C x (fδ φ p v l) * S (fδ φ p v l) x) = C x (pr S φ x - Gm S p v x) := by
    intro x
    unfold εδ fδ
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_mul,
      Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    rw [G_def T hv, Pm_apply]
    unfold pr
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    have c1 : ∀ i, C x (φ i) * S (φ i) x = S (φ i) x * C x (φ i) := fun i => mul_comm _ _
    have c2 : ∀ a, C x (p a) * S (p a) x = S (p a) x * C x (p a) := fun a => mul_comm _ _
    simp only [c1, c2]; ring
  have step : csq S C (εδ (m := m) (ι := ι)) (fδ φ p v) = ∑ k, εδ (m := m) (ι := ι) k * (C (fδ φ p v k) (pr S φ (fδ φ p v k) - Gm S p v (fδ φ p v k))).re := by
    unfold csq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← form, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.re_ofReal_mul]; ring
  rw [step]
  have prφ : ∀ i, pr S φ (φ i) = φ i := fun i => by unfold pr; simp [hφ]
  simp only [Fintype.sum_sum_type, εδ, fδ, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, one_mul, neg_mul,
    Finset.sum_neg_distrib, prφ]
  -- move `γ` to the other side
  have mv1 : ∑ a, C (p a) (pr S φ (p a)) = ∑ i, C (Pm S p (φ i)) (φ i) := by
    have : ∀ i, C (Pm S p (φ i)) (φ i) = ∑ a, S (φ i) (p a) * C (p a) (φ i) := fun i => by
      rw [Pm_apply, pr_left]
      exact Finset.sum_congr rfl fun a _ => by rw [T.hS.symm]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold pr; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have mv2 : C v (pr S φ v) = ∑ i, C (S v (φ i) • v) (φ i) := by
    unfold pr; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, T.hS.symm]
  have mv3 : ∑ a, C (p a) (Gm S p v (p a)) = ∑ a, C (Gm S p v (p a)) (Gm S p v (p a)) := by
    have h0 := cross0 T hv C
    have h1 : ∑ a, C (p a - Gm S p v (p a)) (Gm S p v (p a)) = 0 := by
      have : ∀ a, C (p a - Gm S p v (p a)) (Gm S p v (p a)) = conj (C (Gm S p v (p a)) (p a - Gm S p v (p a))) := fun a => (hC.symm _ _).symm
      simp only [this]; rw [← map_sum, h0, map_zero]
    have h2 : ∀ a, C (p a) (Gm S p v (p a)) = C (Gm S p v (p a)) (Gm S p v (p a)) + C (p a - Gm S p v (p a)) (Gm S p v (p a)) := fun a => by
      rw [← LinearMap.add_apply, ← map_add]; congr 2; abel
    simp only [h2, Finset.sum_add_distrib, h1, add_zero]
  have cg : ∀ i, C (Gm S p v (φ i)) (φ i) = C (Pm S p (φ i)) (φ i) - C (S v (φ i) • v) (φ i) := fun i => by
    rw [G_def T hv, map_sub, LinearMap.sub_apply]
  have t1 : ∑ a, (C (p a) (pr S φ (p a) - Gm S p v (p a))).re = (∑ i, C (Pm S p (φ i)) (φ i)).re - ∑ a, (C (Gm S p v (p a)) (Gm S p v (p a))).re := by
    simp only [map_sub, Complex.sub_re, Finset.sum_sub_distrib]
    rw [← Complex.re_sum, mv1, ← Complex.re_sum, mv3, Complex.re_sum (s := Finset.univ) (f := fun a => C (Gm S p v (p a)) (Gm S p v (p a)))]
  have t2 : (C v (pr S φ v - Gm S p v v)).re = (∑ i, C (S v (φ i) • v) (φ i)).re := by rw [G_v T hv, sub_zero, mv2]
  rw [t1, t2]
  have t3 : ∀ i, (C (φ i - Gm S p v (φ i)) (φ i - Gm S p v (φ i))).re - (C (Gm S p v (φ i)) (Gm S p v (φ i))).re =
      (C (φ i) (φ i - Gm S p v (φ i))).re - (C (Gm S p v (φ i)) (φ i)).re := fun i => by
    rw [map_sub C, LinearMap.sub_apply, map_sub (C (Gm S p v (φ i)))]
    simp only [Complex.sub_re]; ring
  simp only [t3, cg, Complex.sub_re, Finset.sum_sub_distrib, Complex.re_sum]
  ring
end main
end HR
#print axioms HR.csq_δ
