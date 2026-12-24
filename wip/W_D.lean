import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1
import W_A
open MeasureTheory Set Real
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HF


/-- spin-orbital labels: spatial orbital and spin -/
def lab : Fin 10 ≃ Fin 5 × Fin 2 := (finProdFinEquiv (m := 5) (n := 2)).symm

/-- doubly occupied spin-orbitals built from five real spatial orbitals -/
noncomputable def spin {X : Type*} (u : Fin 5 → X → ℝ) (i : Fin 10) (x : X) (σ : Fin 2) : ℂ :=
  if (lab i).2 = σ then
    ((u (lab i).1 x : ℝ) : ℂ) else 0

lemma sum10 {M : Type*} [AddCommMonoid M] (F : Fin 5 × Fin 2 → M) :
    ∑ i : Fin 10, F (lab i) = ∑ k : Fin 5, ∑ s : Fin 2, F (k, s) := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp lab F

lemma isH1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero', fun _ => MemLp.zero', ?_⟩
  intro ψ _ _ α
  simp

theorem closed_shell (u : Fin 5 → E3 → ℝ) (G : Fin 5 → Fin 3 → E3 → ℝ)
    (h1 : ∀ k, IsH1 (fun x => (u k x : ℂ)) (fun α x => (G k α x : ℂ)))
    (orth : ∀ k l, ∫ x, u k x * u l x = if k = l then 1 else 0) (Z : ℝ)
    (hint : ∀ k, Integrable fun x => (∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2) :
    ∃ (φ : Fin 10 → E3 → Fin 2 → ℂ) (g : Fin 10 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      hfEnergy Z φ g = 2 * (∫ x, ∑ k, ((∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2)) +
        ∫ x, ∫ y, (2 * ((∑ k, u k x ^ 2) * ∑ k, u k y ^ 2) - (∑ k, u k x * u k y) ^ 2) / dist x y := by
  refine ⟨spin u, fun i σ α x => spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ, ⟨?_, ?_⟩, ?_⟩
  · intro i σ
    by_cases h : (lab i).2 = σ
    · simp only [spin, if_pos h]
      exact h1 _
    · simp only [spin, if_neg h]
      exact isH1_zero
  · intro i j
    set p : Fin 5 × Fin 2 := lab i with hp
    set q : Fin 5 × Fin 2 := lab j with hq
    have hij : i = j ↔ p = q := by
      rw [hp, hq]; exact (lab.injective.eq_iff).symm
    have e : ∀ σ, ∫ x, starRingEnd ℂ (spin u i x σ) * spin u j x σ =
        if p.2 = σ ∧ q.2 = σ then (((if p.1 = q.1 then 1 else 0 : ℝ)) : ℂ) else 0 := by
      intro σ
      by_cases h1 : p.2 = σ
      · by_cases h2 : q.2 = σ
        · rw [if_pos ⟨h1, h2⟩, ← orth p.1 q.1, ← integral_complex_ofReal]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [spin]
          rw [← hp, ← hq, if_pos h1, if_pos h2, Complex.conj_ofReal]
          push_cast; rfl
        · rw [if_neg (fun h => h2 h.2)]
          simp only [spin]
          rw [← hq]
          simp [if_neg h2]
      · rw [if_neg (fun h => h1 h.1)]
        simp only [spin]
        rw [← hp]
        simp [if_neg h1]
    simp only [e]
    by_cases h : i = j
    · have hpq := hij.1 h
      rw [if_pos h, ← hpq]
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.1.symm)]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h3 : p.2 = σ ∧ q.2 = σ
      · rw [if_pos h3, if_neg]
        · simp
        · intro h4
          exact h (hij.2 (Prod.ext h4 (h3.1.trans h3.2.symm)))
      · rw [if_neg h3]
  · -- the energy
    have one : ∑ i : Fin 10, ∑ σ : Fin 2, (∫ x, ((∑ α, ‖spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ‖ ^ 2) / 2 -
        Z / ‖x‖ * ‖spin u i x σ‖ ^ 2)) = 2 * (∫ x, ∑ k, ((∑ α, G k α x ^ 2) / 2 - Z / ‖x‖ * u k x ^ 2)) := by
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℝ, F = fun p : Fin 5 × Fin 2 => ∫ x, ((∑ α, G p.1 α x ^ 2) / 2 - Z / ‖x‖ * u p.1 x ^ 2) := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, ∑ σ : Fin 2, (∫ x, ((∑ α, ‖spin (fun k (p : Fin 3 × E3) => G k p.1 p.2) i (α, x) σ‖ ^ 2) / 2 -
          Z / ‖x‖ * ‖spin u i x σ‖ ^ 2)) = F
            (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        rw [Finset.sum_eq_single p.2]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [spin, ← hp, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro b _ hb
          simp only [spin, ← hp, if_neg hb.symm]
          simp
        · simp
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF, integral_finsetSum _ fun k _ => hint k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]; ring
    have den : ∀ x, density (spin u) x = 2 * ∑ k, u k x ^ 2 := by
      intro x
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℝ, F = fun p : Fin 5 × Fin 2 => u p.1 x ^ 2 := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, ∑ σ : Fin 2, ‖spin u i x σ‖ ^ 2 =
          F (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        rw [Finset.sum_eq_single p.2]
        · simp only [spin, ← hp, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro b _ hb
          simp only [spin, ← hp, if_neg hb.symm]
          simp
        · simp
      unfold density
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]; ring
    have dm : ∀ x σ y τ, densityMatrix (spin u) x σ y τ =
        if σ = τ then ((∑ k, u k x * u k y : ℝ) : ℂ) else 0 := by
      intro x σ y τ
      obtain ⟨F, hF⟩ : ∃ F : Fin 5 × Fin 2 → ℂ, F = fun p : Fin 5 × Fin 2 => if p.2 = σ ∧ p.2 = τ then ((u p.1 x * u p.1 y : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
      have e : ∀ i : Fin 10, spin u i x σ * starRingEnd ℂ (spin u i y τ) =
          F
            (lab i) := by
        intro i
        rw [hF]
        set p : Fin 5 × Fin 2 := lab i with hp
        simp only [spin, ← hp]
        by_cases h1 : p.2 = σ
        · by_cases h2 : p.2 = τ
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Complex.conj_ofReal]; push_cast; rfl
          · rw [if_neg h2, if_neg (show ¬(p.2 = σ ∧ p.2 = τ) from fun h => h2 h.2)]; simp
        · rw [if_neg h1, if_neg (show ¬(p.2 = σ ∧ p.2 = τ) from fun h => h1 h.1)]; simp
      unfold densityMatrix
      rw [Finset.sum_congr rfl fun i _ => e i, sum10, hF]
      by_cases h : σ = τ
      · subst h
        rw [if_pos rfl, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single σ]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact h (h1.symm.trans h2)
    unfold hfEnergy
    rw [one]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [den, dm, Fin.sum_univ_two]
    norm_num
    rw [show ((∑ k, (u k x : ℂ) * (u k y : ℂ))) = ((∑ k, u k x * u k y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
end HF
#print axioms HF.closed_shell
