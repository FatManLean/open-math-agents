import Y_E
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (Fam energy_eq nuc_int sq_int WW_int)

lemma cmul_self (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- the members of a family as vectors -/
def vec {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (i : Fin N) : Hs :=
  ⟨(φ i, g i), h i⟩

lemma hf_self (Z : ℝ) (a : Hs) : (hf Z a a).re = ∑ σ, (HE.kin (gr a σ) / 2 - Z * ∫ x, ‖vl a x σ‖ ^ 2 / ‖x‖) := by
  rw [hf_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have i1 : Integrable fun x => (∑ α, ‖gr a σ α x‖ ^ 2) / 2 :=
    (integrable_finsetSum _ fun α _ => sq_int ((mem a σ).2.1 α)).div_const 2
  have i2 : Integrable fun x => Z * (‖vl a x σ‖ ^ 2 / ‖x‖) := (nuc_int (mem a σ)).const_mul Z
  have e : ∀ x, hin Z a a σ x = (((∑ α, ‖gr a σ α x‖ ^ 2) / 2 - Z * (‖vl a x σ‖ ^ 2 / ‖x‖) : ℝ) : ℂ) := fun x => by
    unfold hin
    simp only [cmul_self]
    push_cast; ring
  simp only [e]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_sub i1 i2, integral_const_mul, integral_div,
    integral_finsetSum _ fun α _ => sq_int ((mem a σ).2.1 α)]
  rfl

lemma WW_eq {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (z : E3 × E3) :
    ((HE.WW φ z : ℝ) : ℂ) = ∑ i, ∑ j, (win (vec h i) (vec h i) (vec h j) (vec h j) z - win (vec h i) (vec h j) (vec h j) (vec h i) z) := by
  have d : ∀ x, ((density φ x : ℝ) : ℂ) = ∑ i, pd2 (vec h i) (vec h i) x := fun x => by
    unfold density pd2
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by
      rw [cmul_self]; push_cast; rfl
  have dm : ((∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, pd2 (vec h i) (vec h j) z.1 * pd2 (vec h j) (vec h i) z.2 := by
    have : ∀ σ τ, ((‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (conj (φ i z.1 σ) * φ j z.1 σ) * (conj (φ j z.2 τ) * φ i z.2 τ) := fun σ τ => by
      rw [← cmul_self]
      unfold densityMatrix
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [map_mul, Complex.conj_conj]; ring
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_sum, this]
    unfold pd2
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    rfl
  unfold HE.WW
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, d, d, dm, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_div]; rfl

/-- **The energy of the problem is the energy form.** -/
theorem energy_form {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ) :
    hfEnergy Z φ g = en (hf Z) Wf (fun _ : Fin N => (1 : ℝ)) (vec h) := by
  rw [energy_eq h]
  have e1 : tro (hf Z) (fun _ : Fin N => (1 : ℝ)) (vec h) = HE.TT g / 2 - Z * HE.AA φ := by
    unfold tro HE.TT HE.AA
    simp only [one_mul, hf_self]
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    rfl
  have ii : ∀ i j, Integrable (fun z => win (vec h i) (vec h i) (vec h j) (vec h j) z - win (vec h i) (vec h j) (vec h j) (vec h i) z) PP :=
    fun i j => (win_int _ _ _ _).sub (win_int _ _ _ _)
  have e2 : ((HE.DD φ : ℝ) : ℂ) = ∑ i, ∑ j, (Wf (vec h i) (vec h i) (vec h j) (vec h j) - Wf (vec h i) (vec h j) (vec h j) (vec h i)) := by
    unfold HE.DD
    rw [← integral_complex_ofReal]
    simp only [WW_eq h]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ii i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub (win_int _ _ _ _) (win_int _ _ _ _)]; rfl
  have e3 : dir Wf (fun _ : Fin N => (1 : ℝ)) (vec h) - exc Wf (fun _ : Fin N => (1 : ℝ)) (vec h) = HE.DD φ := by
    rw [← Complex.ofReal_re (HE.DD φ), e2, Complex.re_sum]
    unfold dir exc
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sub_re]; ring
  unfold en
  rw [e1, e3]

/-- **A certificate gives the lower bound**: `E` is any lower bound for the reference energies with one valence hole. -/
theorem lower {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (Z : ℝ) (p : ι → Hs) (core : ι → Prop) [DecidablePred core]
    (op : ∀ i j, Sf (p i) (p j) = if i = j then 1 else 0) {Ve C : SF Hs} {O : Hs → SF Hs} {D μ κ e0 E : ℝ}
    (K : Cert Sf (hf Z) Wf p core Ve C O D μ κ e0) (hval : ∃ a, ¬ core a) (hc : Fintype.card ι = M + 1)
    (hE : ∀ v, Val p core v → E ≤ en (hf Z) Wf (Sum.elim (fun _ => 1) fun _ => -1 : ι ⊕ Unit → ℝ) (Sum.elim p fun _ => v) - D / 2 - e0)
    (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ) (hφ : IsAdmissible φ g) : E ≤ hfEnergy Z φ g := by
  have hF : Fam φ g := hφ.1
  obtain ⟨v, hv, h⟩ := single (setup Z p core op) K hval (φ := vec hF) (fun i j => hφ.2 i j) (by rw [hc, Fintype.card_fin])
  rw [energy_form hF]
  exact (hE v hv).trans h
end HR
#print axioms HR.lower
