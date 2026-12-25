import Y_C
open Finset
open scoped ComplexConjugate

namespace HR
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

lemma Herm.add {A B : SF V} (hA : Herm A) (hB : Herm B) : Herm (A + B) :=
  ⟨fun a b => by simp only [LinearMap.add_apply, map_add, hA.symm, hB.symm]⟩
lemma Herm.smulr {A : SF V} (hA : Herm A) (r : ℝ) : Herm ((r : ℂ) • A) :=
  ⟨fun a b => by simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, hA.symm]⟩
lemma Herm.pull {A : SF V} (hA : Herm A) (T : V →ₗ[ℂ] V) : Herm (pull A T) := ⟨fun a b => by simp only [pull_apply, hA.symm]⟩
lemma coreF_herm {S : SF V} (p : ι → V) (core : ι → Prop) [DecidablePred core] : Herm (coreF S p core) :=
  ⟨fun a b => by
    show conj (∑ c ∈ Finset.univ.filter core, conj (S (p c) a) * S (p c) b) = ∑ c ∈ Finset.univ.filter core, conj (S (p c) b) * S (p c) a
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, Complex.conj_conj]; ring⟩

/-- the energy form minus the potential of `η`, seen from `g = P - |v⟩⟨v|` -/
structure IsO (h : SF V) (W : QF V) (p : ι → V) (Ve : SF V) (v : V) (O : SF V) : Prop where
  eq : ∀ a b, O a b = h a b + ∑ c, (W a b (p c) (p c) - W a (p c) (p c) b) - (W a b v v - W a v v b) - Ve a b

/-- the certificate -/
structure Cert (S h : SF V) (W : QF V) (p : ι → V) (core : ι → Prop) [DecidablePred core] (Ve C : SF V) (O : V → SF V)
    (D μ κ e0 : ℝ) : Prop where
  hO : ∀ v, IsO h W p Ve v (O v)
  hOh : ∀ v, Herm (O v)
  hVe : Herm Ve
  hC : Herm C
  hκ : 0 ≤ κ
  /-- positivity of the direct energy of `ρ_δ + η` -/
  hD : ∀ (k : ℕ) (ε : Fin k → ℝ) (f : Fin k → V), 0 ≤ dir W ε f + 2 * tro Ve ε f + D
  /-- one-body inequality on the complement of `g` -/
  h1 : ∀ v, Val p core v → ∀ r, Gm S p v r = 0 →
    (C r r).re + (W v (r - Pm S p r) (r - Pm S p r) v).re ≤ (O v r r).re + μ * (S r r).re + κ * ‖S v r‖ ^ 2
  /-- one-body inequality on `g` -/
  h2 : ∀ v, Val p core v → ∀ u, Gm S p v u = u →
    (C u u).re ≤ -(O v u u).re - μ * (S u u).re - κ * ∑ a ∈ Finset.univ.filter core, ‖S (p a) u‖ ^ 2
  /-- the two-particle inequality, linear in the interaction -/
  h3 : ∀ v, Val p core v → ∀ (k : ℕ) (ε : Fin k → ℝ) (f : Fin k → V),
    -e0 ≤ csq S C ε f + off (O v) (Gm S p v) ε f - exc W ε f / 2 + xpq W (Pm S p) ε f

/-! Signed families can be reindexed. -/
section reindex
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : κ' ≃ κ) (ε : κ → ℝ) (f : κ → V)
lemma tro_re (B : SF V) : tro B (ε ∘ e) (f ∘ e) = tro B ε f := Equiv.sum_comp e fun k => ε k * (B (f k) (f k)).re
lemma dir_re (W : QF V) : dir W (ε ∘ e) (f ∘ e) = dir W ε f := by
  unfold dir
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp e fun l => ε (e k) * ε l * (W (f (e k)) (f (e k)) (f l) (f l)).re
lemma exc_re (W : QF V) : exc W (ε ∘ e) (f ∘ e) = exc W ε f := by
  unfold exc
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp e fun l => ε (e k) * ε l * (W (f (e k)) (f l) (f l) (f (e k))).re
lemma csq_re (S C : SF V) : csq S C (ε ∘ e) (f ∘ e) = csq S C ε f := by
  unfold csq
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp e fun l => ε (e k) * ε l * (C (f (e k)) (f l) * S (f l) (f (e k))).re
lemma off_re (O : SF V) (G : V →ₗ[ℂ] V) : off O G (ε ∘ e) (f ∘ e) = off O G ε f :=
  Equiv.sum_comp e fun k => ε k * (2 * (O (G (f k)) (f k - G (f k))).re)
lemma xpq_re (W : QF V) (P : V →ₗ[ℂ] V) : xpq W P (ε ∘ e) (f ∘ e) = xpq W P ε f := by
  unfold xpq
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun l _ => by
    congr 1
    exact Equiv.sum_comp e fun k => ε k * (W (P (f k)) (f (e l) - P (f (e l))) (f (e l) - P (f (e l))) (P (f k))).re
end reindex

/-- **The single-certificate reduction.**  If a certificate exists, every orthonormal family with one member fewer than the reference
has energy at least that of some reference family with one valence hole, minus `D/2 + e0`. -/
theorem single {S h : SF V} {W : QF V} {p : ι → V} {core : ι → Prop} [DecidablePred core] (T : Setup S h W p core)
    {Ve C : SF V} {O : V → SF V} {D μ κ e0 : ℝ} (K : Cert S h W p core Ve C O D μ κ e0)
    (hval : ∃ a, ¬ core a) {φ : m → V} (hφ : ∀ i j, S (φ i) (φ j) = if i = j then 1 else 0)
    (hc : Fintype.card ι = Fintype.card m + 1) :
    ∃ v, Val p core v ∧
      en h W (Sum.elim (fun _ => 1) fun _ => -1 : ι ⊕ Unit → ℝ) (Sum.elim p fun _ => v) - D / 2 - e0 ≤ en h W (fun _ : m => (1 : ℝ)) φ := by
  obtain ⟨v, hv, hlam⟩ := direction T hφ (by omega) hval
  refine ⟨v, hv, ?_⟩
  -- the signed family `δ`
  have hε : (Sum.elim (fun _ : m => (1 : ℝ)) fun l => -(Sum.elim (fun _ => 1) fun _ => -1 : ι ⊕ Unit → ℝ) l) = εδ (m := m) (ι := ι) := by
    funext k; rcases k with i | a | u <;> simp [εδ]
  have ex := expand T.hW h (fun _ : m => (1 : ℝ)) φ (Sum.elim (fun _ => 1) fun _ => -1 : ι ⊕ Unit → ℝ) (Sum.elim p fun _ => v) (O v + Ve)
    (fun a b => by
      rw [LinearMap.add_apply, LinearMap.add_apply, (K.hO v).eq]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
        Complex.ofReal_neg, neg_mul]
      ring)
  rw [hε] at ex
  change en h W (fun _ : m => (1 : ℝ)) φ = _ + tro (O v + Ve) εδ (fδ φ p v) + (dir W εδ (fδ φ p v) - exc W εδ (fδ φ p v)) / 2 at ex
  have trs : tro (O v + Ve) (εδ (m := m) (ι := ι)) (fδ φ p v) = tro (O v) εδ (fδ φ p v) + tro Ve εδ (fδ φ p v) := by
    unfold tro
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.add_apply, LinearMap.add_apply, Complex.add_re]; ring
  -- use the certificate on the reindexed family
  let e := (Fintype.equivFin (m ⊕ (ι ⊕ Unit))).symm
  have d0 := K.hD _ (εδ ∘ e) (fδ φ p v ∘ e)
  rw [dir_re, tro_re] at d0
  have c0 := K.h3 v hv _ (εδ ∘ e) (fδ φ p v ∘ e)
  rw [csq_re, off_re, exc_re, xpq_re] at c0
  -- the exchange that was dropped
  set q : m → V := fun i => φ i - Pm S p (φ i) with hq
  have KQ : xpq W (Pm S p) (εδ (m := m) (ι := ι)) (fδ φ p v) ≤ ∑ i, (W v (q i) (q i) v).re := by
    have zp : ∀ a, p a - Pm S p (p a) = 0 := fun a => by rw [P_p T hv, sub_self]
    have zv : v - Pm S p v = 0 := by rw [P_v T hv, sub_self]
    have e1 : xpq W (Pm S p) (εδ (m := m) (ι := ι)) (fδ φ p v) = ∑ j, (∑ i, (W (Pm S p (φ i)) (q j) (q j) (Pm S p (φ i))).re -
        ∑ a, (W (p a) (q j) (q j) (p a)).re + (W v (q j) (q j) v).re) := by
      unfold xpq εδ fδ
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, Finset.univ_unique,
        Finset.sum_singleton, zp, zv, map_zero, LinearMap.zero_apply, Complex.zero_re, Finset.sum_const_zero, neg_zero, add_zero, P_p T hv, P_v T hv]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    refine Finset.sum_le_sum fun j _ => ?_
    have hY : Herm (exF W (q j)) := ⟨fun a b => by rw [exF_apply, exF_apply, T.hW.conj', T.hW.swap]⟩
    have := trace_compress T.hS T.pS T.op hφ hY (fun c => T.xpos _ _)
    simp only [exF_apply, ← Pm_apply] at this
    linarith
  -- one-body part
  have tO := tro_δ T hv (φ := φ) (O v) (K.hOh v)
  have oO := off_δ T hv (φ := φ) (O v)
  have cC := csq_δ T hv hφ C K.hC
  set G := Gm S p v with hG
  let X : SF V := ((-1 : ℝ) : ℂ) • O v + (((-1 : ℝ) : ℂ) • C + (((-μ : ℝ) : ℂ) • S + ((-κ : ℝ) : ℂ) • coreF S p core))
  have hX : Herm X := ((K.hOh v).smulr _).add ((K.hC.smulr _).add ((T.hS.smulr _).add ((coreF_herm p core).smulr _)))
  have Xre : ∀ u, (X u u).re = -(O v u u).re - (C u u).re - μ * (S u u).re - κ * ∑ a ∈ Finset.univ.filter core, ‖S (p a) u‖ ^ 2 := by
    intro u
    simp only [X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [coreF_self]; ring
  have Xpos : ∀ u, G u = u → 0 ≤ (X u u).re := fun u hu => by rw [Xre]; have := K.h2 v hv u hu; linarith
  have tc := trace_compress T.hS T.pS T.op hφ (hX.pull G) (fun c => by rw [pull_apply]; exact Xpos _ (G_G T hv _))
  simp only [pull_apply, ← Pm_apply, G_P T hv] at tc
  simp only [Xre] at tc
  -- traces of the identity and of the core projection
  have core_G : ∀ a ∈ Finset.univ.filter core, ∀ x, S (p a) (G x) = S (p a) x := by
    intro a ha x
    have ha' : core a := (Finset.mem_filter.1 ha).2
    rw [hG, G_def T hv, map_sub, map_smul, core_v T hv ha', smul_zero, sub_zero, Pm_apply, S_e_pr T.op]
  have idG : ∑ a, (S (G (p a)) (G (p a))).re = Fintype.card ι - 1 := by
    rw [hG, ← ref_trace T hv S T.hS, v_unit T hv]
    simp only [T.op, if_true, Complex.one_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have coreG : ∑ a, ∑ c ∈ Finset.univ.filter core, ‖S (p c) (G (p a))‖ ^ 2 = ((Finset.univ.filter core).card : ℝ) := by
    rw [Finset.sum_comm]
    have : ∀ c ∈ Finset.univ.filter core, ∑ a, ‖S (p c) (G (p a))‖ ^ 2 = 1 := by
      intro c hc'
      simp only [core_G c hc', T.op]
      rw [Finset.sum_eq_single c] <;> simp +contextual [eq_comm]
    rw [Finset.sum_congr rfl this]; simp
  have rn : ∀ i, (S (φ i - G (φ i)) (φ i - G (φ i))).re = 1 - (S (G (φ i)) (G (φ i))).re := by
    intro i
    have h1 := split T hv S T.hS (φ i)
    have h2 : S (G (φ i)) (φ i - G (φ i)) = 0 := by
      have a1 : S (G (φ i)) (φ i) = S (G (φ i)) (Pm S p (φ i)) := by
        have : Pm S p (G (φ i)) = G (φ i) := P_G T hv _
        rw [← this]
        rw [Pm_apply, Pm_apply, pr_left, pr_left]
        exact Finset.sum_congr rfl fun a _ => by rw [S_e_pr T.op]
      have a2 : S (G (φ i)) v = 0 := by rw [← T.hS.symm, v_G T hv, map_zero]
      rw [map_sub, a1, hG, G_def T hv (φ i), map_sub (S (Pm S p (φ i) - S v (φ i) • v)), ← G_def T hv, map_smul, a2, smul_zero, sub_zero, sub_self]
    rw [← hG, h2, hφ, if_pos rfl] at h1
    simp only [Complex.one_re, Complex.zero_re, mul_zero, add_zero] at h1
    linarith
  have b1 : ∀ i, (C (φ i - G (φ i)) (φ i - G (φ i))).re + (W v (q i) (q i) v).re ≤
      (O v (φ i - G (φ i)) (φ i - G (φ i))).re + μ * (1 - (S (G (φ i)) (G (φ i))).re) + κ * ‖S v (φ i)‖ ^ 2 := by
    intro i
    have h0 : G (φ i - G (φ i)) = 0 := by rw [map_sub, hG, G_G T hv, sub_self]
    have h1 := K.h1 v hv (φ i - G (φ i)) h0
    have h2 : φ i - G (φ i) - Pm S p (φ i - G (φ i)) = q i := by
      rw [map_sub, hG, P_G T hv, hq]; abel
    have h3 : S v (φ i - G (φ i)) = S v (φ i) := by rw [map_sub, hG, v_G T hv, sub_zero]
    rwa [h2, h3, rn] at h1
  have sO : ∀ i, (O v (φ i) (φ i)).re = (O v (G (φ i)) (G (φ i))).re + 2 * (O v (G (φ i)) (φ i - G (φ i))).re +
      (O v (φ i - G (φ i)) (φ i - G (φ i))).re := fun i => split T hv (O v) (K.hOh v) (φ i)
  have sb := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset m)) => b1 i
  simp only [sO] at tO
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, idG, coreG] at tc tO oO cC sb hlam
  have cG : ∀ i, ∑ a ∈ Finset.univ.filter core, ‖S (p a) (G (φ i))‖ ^ 2 = ∑ a ∈ Finset.univ.filter core, ‖S (p a) (φ i)‖ ^ 2 := fun i =>
    Finset.sum_congr rfl fun a ha => by rw [core_G a ha]
  simp only [cG] at tc
  rw [Finset.sum_comm] at hlam
  have card' : (Fintype.card ι : ℝ) = Fintype.card m + 1 := by exact_mod_cast hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at sb hlam
  have lam := mul_le_mul_of_nonneg_left hlam K.hκ
  rw [card'] at tc
  rw [ex, trs]
  nlinarith [tc, tO, oO, cC, sb, lam, KQ, c0, d0]
end HR
#print axioms HR.single
