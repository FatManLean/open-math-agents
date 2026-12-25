import Y_A
open Finset
open scoped ComplexConjugate

namespace HR
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- the two-electron form `W a b c d = ∫∫ conj a b (x) conj c d (y) / |x-y|` -/
abbrev QF (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ⋆[ℂ] V →ₗ[ℂ] V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

/-! ### Signed families of rank-one kernels -/
section fam
variable {κ : Type} [Fintype κ]
noncomputable def tro (B : SF V) (ε : κ → ℝ) (f : κ → V) : ℝ := ∑ k, ε k * (B (f k) (f k)).re
noncomputable def dir (W : QF V) (ε : κ → ℝ) (f : κ → V) : ℝ := ∑ k, ∑ l, ε k * ε l * (W (f k) (f k) (f l) (f l)).re
noncomputable def exc (W : QF V) (ε : κ → ℝ) (f : κ → V) : ℝ := ∑ k, ∑ l, ε k * ε l * (W (f k) (f l) (f l) (f k)).re
/-- `tr C δ²` -/
noncomputable def csq (S C : SF V) (ε : κ → ℝ) (f : κ → V) : ℝ := ∑ k, ∑ l, ε k * ε l * (C (f k) (f l) * S (f l) (f k)).re
/-- the energy of a signed family -/
noncomputable def en (h : SF V) (W : QF V) (ε : κ → ℝ) (f : κ → V) : ℝ := tro h ε f + (dir W ε f - exc W ε f) / 2
end fam

/-- symmetry of the two-electron form -/
structure Sym (W : QF V) : Prop where
  swap : ∀ a b c d, W a b c d = W c d a b
  conj' : ∀ a b c d, conj (W a b c d) = W b a d c

/-- second-order expansion of the energy -/
lemma expand {W : QF V} (hW : Sym W) (h : SF V) {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂] (ε₁ : κ₁ → ℝ) (f₁ : κ₁ → V)
    (ε₂ : κ₂ → ℝ) (f₂ : κ₂ → V) (F : SF V)
    (hF : ∀ a b, F a b = h a b + ∑ l, (ε₂ l : ℂ) * (W a b (f₂ l) (f₂ l) - W a (f₂ l) (f₂ l) b)) :
    en h W ε₁ f₁ = en h W ε₂ f₂ + tro F (Sum.elim ε₁ fun l => -ε₂ l) (Sum.elim f₁ f₂) +
      (dir W (Sum.elim ε₁ fun l => -ε₂ l) (Sum.elim f₁ f₂) - exc W (Sum.elim ε₁ fun l => -ε₂ l) (Sum.elim f₁ f₂)) / 2 := by
  have F1 : ∀ x, (F x x).re = (h x x).re + ∑ l, ε₂ l * ((W x x (f₂ l) (f₂ l)).re - (W x (f₂ l) (f₂ l) x).re) := by
    intro x
    rw [hF, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.re_ofReal_mul, Complex.sub_re]
  have s1 : ∀ x y, (W x x y y).re = (W y y x x).re := fun x y => by rw [hW.swap]
  have s2 : ∀ x y, (W x y y x).re = (W y x x y).re := fun x y => by rw [hW.swap]
  unfold en tro dir exc
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, F1, mul_add, neg_mul, mul_neg, neg_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have t1 : ∑ x, ∑ y, ε₂ x * ε₁ y * (W (f₂ x) (f₂ x) (f₁ y) (f₁ y)).re = ∑ y, ∑ x, ε₁ y * (ε₂ x * (W (f₁ y) (f₁ y) (f₂ x) (f₂ x)).re) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [s1]; ring
  have t2 : ∑ x, ∑ y, ε₂ x * ε₁ y * (W (f₂ x) (f₁ y) (f₁ y) (f₂ x)).re = ∑ y, ∑ x, ε₁ y * (ε₂ x * (W (f₁ y) (f₂ x) (f₂ x) (f₁ y)).re) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [s2]; ring
  have t3 : ∑ y, ∑ x, ε₁ y * ε₂ x * (W (f₁ y) (f₁ y) (f₂ x) (f₂ x)).re = ∑ y, ∑ x, ε₁ y * (ε₂ x * (W (f₁ y) (f₁ y) (f₂ x) (f₂ x)).re) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have t4 : ∑ y, ∑ x, ε₁ y * ε₂ x * (W (f₁ y) (f₂ x) (f₂ x) (f₁ y)).re = ∑ y, ∑ x, ε₁ y * (ε₂ x * (W (f₁ y) (f₂ x) (f₂ x) (f₁ y)).re) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have t5 : ∑ y, ∑ x, ε₂ y * ε₂ x * (W (f₂ y) (f₂ y) (f₂ x) (f₂ x)).re = ∑ y, ∑ x, ε₂ y * (ε₂ x * (W (f₂ y) (f₂ y) (f₂ x) (f₂ x)).re) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have t6 : ∑ y, ∑ x, ε₂ y * ε₂ x * (W (f₂ y) (f₂ x) (f₂ x) (f₂ y)).re = ∑ y, ∑ x, ε₂ y * (ε₂ x * (W (f₂ y) (f₂ x) (f₂ x) (f₂ y)).re) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [t1, t2, t3, t4, t5, t6]
  ring

/-! ### The reference projection -/
variable {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- `P` and `G = P - |v⟩⟨v|` as linear maps -/
noncomputable def Pm (S : SF V) (p : ι → V) : V →ₗ[ℂ] V := ∑ a, (S (p a)).smulRight (p a)
noncomputable def Gm (S : SF V) (p : ι → V) (v : V) : V →ₗ[ℂ] V := Pm S p - (S v).smulRight v

lemma Pm_apply (S : SF V) (p : ι → V) (x : V) : Pm S p x = pr S p x := by
  unfold Pm pr; simp [LinearMap.sum_apply]
lemma Gm_apply (S : SF V) (p : ι → V) (v x : V) : Gm S p v x = pr S p x - S v x • v := by
  unfold Gm; rw [LinearMap.sub_apply, Pm_apply]; simp

/-- pull back a form along a linear map -/
noncomputable def pull (X : SF V) (T : V →ₗ[ℂ] V) : SF V :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => X (T a) (T b))
    (fun a b c => by rw [map_add, map_add, LinearMap.add_apply]) (fun r a b => by rw [map_smul, LinearMap.map_smulₛₗ]; rfl)
    (fun a b c => by rw [map_add, map_add]) (fun r a b => by rw [map_smul, map_smul]; rfl)
lemma pull_apply (X : SF V) (T : V →ₗ[ℂ] V) (a b : V) : pull X T a b = X (T a) (T b) := rfl

/-- everything that the reduction needs -/
structure Setup (S h : SF V) (W : QF V) (p : ι → V) (core : ι → Prop) [DecidablePred core] : Prop where
  hS : Herm S
  pS : Pos S
  hh : Herm h
  hW : Sym W
  xpos : ∀ a b, 0 ≤ (W a b b a).re
  op : ∀ i j, S (p i) (p j) = if i = j then 1 else 0

/-- `v` is a unit vector in the span of the valence orbitals -/
def Val (p : ι → V) (core : ι → Prop) (v : V) : Prop :=
  ∃ c : ι → ℂ, (∀ a, core a → c a = 0) ∧ ∑ a, ‖c a‖ ^ 2 = 1 ∧ v = ∑ a, c a • p a

section geom
variable {S h : SF V} {W : QF V} {p : ι → V} {core : ι → Prop} [DecidablePred core] (T : Setup S h W p core)
include T

lemma S_comb (c : ι → ℂ) (a : ι) : S (p a) (∑ b, c b • p b) = c a := by
  rw [map_sum]; simp [T.op]
lemma S_comb' (c : ι → ℂ) (x : V) : S (∑ b, c b • p b) x = ∑ b, conj (c b) * S (p b) x := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
lemma S_comb_self (c : ι → ℂ) : S (∑ b, c b • p b) (∑ b, c b • p b) = ((∑ b, ‖c b‖ ^ 2 : ℝ) : ℂ) := by
  rw [S_comb' T]; push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [S_comb T, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
lemma pr_comb (c : ι → ℂ) : pr S p (∑ b, c b • p b) = ∑ b, c b • p b := by
  unfold pr; exact Finset.sum_congr rfl fun a _ => by rw [S_comb T]

/-- the hole: a unit vector in the span of `p` orthogonal to all `φ` -/
lemma hole {φ : m → V} (hc : Fintype.card m < Fintype.card ι) :
    ∃ c : ι → ℂ, ∑ a, ‖c a‖ ^ 2 = 1 ∧ ∀ i, S (φ i) (∑ a, c a • p a) = 0 := by
  let A : (ι → ℂ) →ₗ[ℂ] (m → ℂ) :=
    { toFun := fun c i => ∑ a, c a * S (φ i) (p a)
      map_add' := fun c c' => by funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨c, hc1, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hA : ∀ i, ∑ a, c a * S (φ i) (p a) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hc1) i
  set n := ∑ a, ‖c a‖ ^ 2 with hn
  have n0 : 0 < n := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by by_contra hh; push Not at hh; exact hc0 (funext hh)
    have h1 : ‖c j‖ ^ 2 ≤ n := Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : 0 < ‖c j‖ ^ 2 := by have := norm_pos_iff.2 hj; positivity
    linarith
  refine ⟨fun a => (((√n)⁻¹ : ℝ) : ℂ) * c a, ?_, fun i => ?_⟩
  · have : ∀ a, ‖(((√n)⁻¹ : ℝ) : ℂ) * c a‖ ^ 2 = n⁻¹ * ‖c a‖ ^ 2 := fun a => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n0.le]
    simp only [this]
    rw [← Finset.mul_sum, ← hn, inv_mul_cancel₀ n0.ne']
  · rw [map_sum]
    have : ∀ a, S (φ i) (((((√n)⁻¹ : ℝ) : ℂ) * c a) • p a) = (((√n)⁻¹ : ℝ) : ℂ) * (c a * S (φ i) (p a)) := fun a => by
      rw [map_smul, smul_eq_mul, mul_assoc]
    simp only [this]
    rw [← Finset.mul_sum, hA, mul_zero]

/-- the valence direction of the hole: the density on `v` is paid for by core holes -/
lemma direction {φ : m → V} (hφ : ∀ i j, S (φ i) (φ j) = if i = j then 1 else 0) (hc : Fintype.card m < Fintype.card ι)
    (hval : ∃ a, ¬ core a) :
    ∃ v, Val p core v ∧ ∑ i, ‖S v (φ i)‖ ^ 2 ≤ ∑ a ∈ Finset.univ.filter core, (1 - ∑ i, ‖S (p a) (φ i)‖ ^ 2) := by
  obtain ⟨c, c1, c2⟩ := hole T (φ := φ) hc
  set u := ∑ a, c a • p a with hu
  set q := ∑ a ∈ Finset.univ.filter (fun a => ¬ core a), ‖c a‖ ^ 2 with hq
  have q0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => by positivity
  -- Bessel for the family `φ` together with `u`
  have B : ∀ x, ‖S u x‖ ^ 2 + ∑ i, ‖S (φ i) x‖ ^ 2 ≤ (S x x).re := by
    intro x
    have on : ∀ i j : Option m, S ((fun o : Option m => o.elim u φ) i) ((fun o : Option m => o.elim u φ) j) = if i = j then 1 else 0 := by
      rintro (_ | i) (_ | j)
      · simp only [Option.elim, if_true]; rw [hu, S_comb_self T, c1]; simp
      · simp only [Option.elim]; rw [← T.hS.symm, c2]; simp
      · simp only [Option.elim]; rw [c2]; simp
      · simp only [Option.elim]; rw [hφ]; simp
    have := bessel T.hS T.pS on x
    rwa [Fintype.sum_option] at this
  have core1 : ∑ a ∈ Finset.univ.filter core, ‖c a‖ ^ 2 = 1 - q := by
    rw [← c1, hq, ← Finset.sum_filter_add_sum_filter_not Finset.univ core]; ring
  have low : 1 - q ≤ ∑ a ∈ Finset.univ.filter core, (1 - ∑ i, ‖S (p a) (φ i)‖ ^ 2) := by
    rw [← core1]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := B (p a)
    rw [T.op, if_pos rfl, Complex.one_re, ← T.hS.symm, S_comb T, RCLike.norm_conj] at h1
    have h2 : ∀ i, ‖S (φ i) (p a)‖ = ‖S (p a) (φ i)‖ := fun i => by rw [← T.hS.symm, RCLike.norm_conj]
    simp only [h2] at h1
    linarith
  have nrm : ∀ v, Val p core v → (S v v).re = 1 := by
    rintro v ⟨d, _, d1, rfl⟩
    rw [S_comb_self T, d1]; simp
  have flip : ∀ v i, ‖S (φ i) v‖ = ‖S v (φ i)‖ := fun v i => by rw [← T.hS.symm, RCLike.norm_conj]
  by_cases hq0 : q = 0
  · obtain ⟨a, ha⟩ := hval
    have hv : Val p core (p a) := ⟨Pi.single a 1, fun b hb => by
      by_cases hab : b = a
      · subst hab; exact absurd hb ha
      · simp [hab], by simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)], by simp [Pi.single_apply]⟩
    refine ⟨p a, hv, le_trans ?_ low⟩
    have := B (p a)
    rw [nrm _ hv] at this
    simp only [flip] at this
    have h3 : 0 ≤ ‖S u (p a)‖ ^ 2 := by positivity
    rw [hq0]; linarith
  · have qp : 0 < q := lt_of_le_of_ne q0 (Ne.symm hq0)
    set d : ι → ℂ := fun a => if core a then 0 else (((√q)⁻¹ : ℝ) : ℂ) * c a with hd
    have dn : ∑ a, ‖d a‖ ^ 2 = 1 := by
      have : ∀ a, ‖d a‖ ^ 2 = if core a then 0 else q⁻¹ * ‖c a‖ ^ 2 := fun a => by
        simp only [hd]; split_ifs
        · simp
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt qp.le]
      simp only [this]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, ← hq, inv_mul_cancel₀ qp.ne']
    have hv : Val p core (∑ a, d a • p a) := ⟨d, fun a ha => by simp [hd, ha], dn, rfl⟩
    refine ⟨_, hv, le_trans ?_ low⟩
    have h1 := B (∑ a, d a • p a)
    rw [nrm _ hv] at h1
    simp only [flip] at h1
    have h2 : S u (∑ a, d a • p a) = ((√q : ℝ) : ℂ) := by
      rw [hu, S_comb' T]
      simp only [S_comb T]
      have : ∀ a, conj (c a) * d a = if core a then 0 else (((√q)⁻¹ * ‖c a‖ ^ 2 : ℝ) : ℂ) := fun a => by
        simp only [hd]; split_ifs
        · simp
        · rw [mul_left_comm, mul_comm (conj (c a)), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      simp only [this]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Complex.ofReal_sum, ← Finset.mul_sum, ← hq]
      congr 1
      have hs : √q ≠ 0 := (Real.sqrt_pos.2 qp).ne'
      field_simp
      exact (Real.sq_sqrt qp.le).symm
    rw [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt qp.le] at h1
    linarith
end geom
end HR
#print axioms HR.expand
#print axioms HR.direction
