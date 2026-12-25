import X_G
import X_H
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

/-- squared norm of an orbital -/
noncomputable def nr (a : E3 → Fin 2 → ℂ) : ℝ := ∑ σ, ∫ x, ‖a x σ‖ ^ 2
lemma nr_nonneg (a : E3 → Fin 2 → ℂ) : 0 ≤ nr a := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
lemma ip_nr (a : E3 → Fin 2 → ℂ) : ip a a = (nr a : ℂ) := ip_self a

/-! ### Filling an empty orbital -/

lemma WW_fill {φ : Fin N → E3 → Fin 2 → ℂ} {k : Fin N} (hk : ∀ x σ, φ k x σ = 0) (h : E3 → Fin 2 → ℂ) (z : E3 × E3) :
    WW (Function.update φ k h) z ≤ WW φ z +
      2 * (density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 + (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) := by
  classical
  set r : E3 → ℝ := fun x => ∑ σ, ‖h x σ‖ ^ 2 with hr
  have dn : ∀ x, density (Function.update φ k h) x = density φ x + r x := by
    intro x
    unfold density
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add (Finset.univ) (fun i => ∑ σ, ‖φ i x σ‖ ^ 2) (Finset.mem_univ k)]
    have e1 : ∑ i ∈ Finset.univ.erase k, ∑ σ, ‖Function.update φ k h i x σ‖ ^ 2 = ∑ i ∈ Finset.univ.erase k, ∑ σ, ‖φ i x σ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e1, Function.update_self]
    simp [hk, hr]
  have gm : ∀ σ τ, densityMatrix (Function.update φ k h) z.1 σ z.2 τ = densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ) := by
    intro σ τ
    unfold densityMatrix
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add (Finset.univ) (fun i => φ i z.1 σ * conj (φ i z.2 τ)) (Finset.mem_univ k)]
    have e1 : ∑ i ∈ Finset.univ.erase k, Function.update φ k h i z.1 σ * conj (Function.update φ k h i z.2 τ) =
        ∑ i ∈ Finset.univ.erase k, φ i z.1 σ * conj (φ i z.2 τ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [e1, Function.update_self]
    simp [hk]
  have r0 : ∀ x, 0 ≤ r x := fun x => Finset.sum_nonneg fun _ _ => by positivity
  have d0 := density_nonneg φ
  set A := ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 with hA
  have hA1 : A ≤ density φ z.1 * density φ z.2 := dm_le φ z.1 z.2
  have hp : ∑ σ, ∑ τ, ‖h z.1 σ * conj (h z.2 τ)‖ ^ 2 = r z.1 * r z.2 := by
    simp only [hr, norm_mul, RCLike.norm_conj, mul_pow, Finset.sum_mul_sum]
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  -- the exchange term can only drop by the cross term
  have cross : A + r z.1 * r z.2 - (density φ z.1 * r z.2 + r z.1 * density φ z.2) ≤
      ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ)‖ ^ 2 := by
    have pt : ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) ≤ ‖a + b‖ ^ 2 := by
      intro a b
      have h1 : |‖a‖ - ‖b‖| ≤ ‖a + b‖ := by
        have := abs_norm_sub_norm_le a (-b)
        rwa [norm_neg, sub_neg_eq_add] at this
      have h2 : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a + b‖ ^ 2 := by
        rw [← sq_abs (‖a‖ - ‖b‖)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    have s1 : A + r z.1 * r z.2 - 2 * ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ ≤
        ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ + h z.1 σ * conj (h z.2 τ)‖ ^ 2 := by
      rw [hA, ← hp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun τ _ => pt _ _
    have s2 : 2 * ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ ≤
        density φ z.1 * r z.2 + r z.1 * density φ z.2 := by
      set X := ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ * ‖h z.1 σ * conj (h z.2 τ)‖ with hX
      have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have cs : X ^ 2 ≤ A * (r z.1 * r z.2) := by
        rw [hX, hA, ← hp, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have cs2 : X ^ 2 ≤ (density φ z.1 * density φ z.2) * (r z.1 * r z.2) :=
        cs.trans (mul_le_mul_of_nonneg_right hA1 (mul_nonneg (r0 _) (r0 _)))
      have p1 : 0 ≤ density φ z.1 * r z.2 := mul_nonneg (d0 _) (r0 _)
      have p2 : 0 ≤ r z.1 * density φ z.2 := mul_nonneg (r0 _) (d0 _)
      have cs3 : (2 * X) ^ 2 ≤ (density φ z.1 * r z.2 + r z.1 * density φ z.2) ^ 2 := by
        nlinarith [sq_nonneg (density φ z.1 * r z.2 - r z.1 * density φ z.2)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 cs3
    linarith
  unfold WW
  rw [dn, dn]
  simp only [gm]
  rw [← add_div, mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ dist_nonneg
  nlinarith

set_option maxHeartbeats 1000000 in
/-- an empty orbital can be filled at an arbitrarily small cost -/
theorem fill {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g) {k : Fin N}
    (hk : ∀ x σ, φ k x σ = 0) (hg : ∀ σ α x, g k σ α x = 0) {Z : ℝ} (hZ : 0 ≤ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E3 → Fin 2 → ℂ) (gh : Fin 2 → Fin 3 → E3 → ℂ), Fam (Function.update φ k h) (Function.update g k gh) ∧
      nr h = 1 ∧ (∀ i, ip (φ i) h = 0) ∧
      hfEnergy Z (Function.update φ k h) (Function.update g k gh) ≤ hfEnergy Z φ g + ε := by
  classical
  set R := ∑ i, nr (φ i) with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun i _ => nr_nonneg _
  -- choose the kinetic energy small enough
  set δ : ℝ := ε / (4 * (R + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨u, gu, u1, u2, u3, u4⟩ := spread (fun i x => φ i x 0) (fun i => (hF i 0).1) (ε := min (δ ^ 2 / 4) ε) (by positivity)
  have u3a : kin gu ≤ δ ^ 2 / 4 := u3.trans (min_le_left _ _)
  have u3b : kin gu ≤ ε := u3.trans (min_le_right _ _)
  set h : E3 → Fin 2 → ℂ := fun x σ => if σ = 0 then u x else 0 with hh
  set gh : Fin 2 → Fin 3 → E3 → ℂ := fun σ α x => if σ = 0 then gu α x else 0 with hgh
  have hH : ∀ σ, IsH1 (fun x => h x σ) (gh σ) := by
    intro σ
    by_cases hσ : σ = 0
    · simp only [hh, hgh, hσ, if_true]; exact u1
    · simp only [hh, hgh, hσ, if_false]; exact h1_zero
  have hF' : Fam (Function.update φ k h) (Function.update g k gh) := by
    intro i σ
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; exact hH σ
    · simp only [Function.update_of_ne hi]; exact hF i σ
  have rh : ∀ x, ∑ σ, ‖h x σ‖ ^ 2 = ‖u x‖ ^ 2 := by
    intro x; rw [Fin.sum_univ_two]; simp [hh]
  have nh : nr h = 1 := by
    unfold nr; rw [Fin.sum_univ_two]; simp [hh, u2]
  refine ⟨h, gh, hF', nh, fun i => ?_, ?_⟩
  · unfold ip; rw [Fin.sum_univ_two]
    simp only [hh, if_true, Fin.isValue, one_ne_zero, if_false, mul_zero, integral_zero, add_zero]
    exact u4 i
  · rw [energy_eq hF', energy_eq hF]
    have t1 : TT (Function.update g k gh) = TT g + kin gu := by
      unfold TT
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add (Finset.univ) (fun i => ∑ σ, kin (g i σ)) (Finset.mem_univ k)]
      have e1 : ∑ i ∈ Finset.univ.erase k, ∑ σ, kin (Function.update g k gh i σ) = ∑ i ∈ Finset.univ.erase k, ∑ σ, kin (g i σ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have e2 : ∑ σ, kin (g k σ) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        unfold kin
        simp [hg]
      have e3 : ∑ σ, kin (gh σ) = kin gu := by
        rw [Fin.sum_univ_two]
        have : kin (gh 1) = 0 := by unfold kin; simp [hgh]
        rw [this, add_zero]
        simp [hgh]
      rw [e1, Function.update_self, e2, e3, add_zero]
    have a1 : AA φ ≤ AA (Function.update φ k h) := by
      unfold AA
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => ?_
      by_cases hi : i = k
      · subst hi
        simp only [hk]
        have : 0 ≤ ∫ x, ‖Function.update φ i h i x σ‖ ^ 2 / ‖x‖ := integral_nonneg fun _ => by positivity
        simpa using this
      · rw [Function.update_of_ne hi]
    -- the interaction with the new orbital
    have pr : ∀ i σ, Integrable (fun z : E3 × E3 => ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) ∧
        ∫ z : E3 × E3, ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ (∫ x, ‖φ i x σ‖ ^ 2) * δ := by
      intro i σ
      obtain ⟨j1, j2⟩ := coul_pair (hF i σ).1 u1
      refine ⟨j1, (j2 (1 / (2 * δ)) (by positivity)).trans ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => by positivity)
      rw [u2]
      have : 1 / (2 * δ) * (4 * kin gu) ≤ 1 / (2 * δ) * (4 * (δ ^ 2 / 4)) := by gcongr
      have e1 : 1 / (2 * δ) * (4 * (δ ^ 2 / 4)) = δ / 2 := by field_simp
      have e2 : 1 / (4 * (1 / (2 * δ))) = δ / 2 := by field_simp; norm_num
      linarith
    have e1 : (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) =
        fun z => ∑ i, ∑ σ, ‖φ i z.1 σ‖ ^ 2 * ‖u z.2‖ ^ 2 / dist z.1 z.2 := by
      funext z
      rw [rh]; unfold density
      simp only [Finset.sum_mul, Finset.sum_div]
    have I1 : Integrable (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
      rw [e1]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => (pr i σ).1
    have V1 : ∫ z : E3 × E3, density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ R * δ := by
      rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => (pr i σ).1, hR, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ fun σ _ => (pr i σ).1]
      unfold nr
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun σ _ => (pr i σ).2
    have e2 : (fun z : E3 × E3 => (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) =
        fun z => (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2) z.swap := by
      funext z
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [dist_comm, mul_comm]
    have I2 : Integrable (fun z : E3 × E3 => (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
      rw [e2]; exact I1.swap
    have V2 : ∫ z : E3 × E3, (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤ R * δ := by
      rw [e2]
      refine le_trans (le_of_eq ?_) V1
      exact integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
        (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2)
    have d1 : DD (Function.update φ k h) ≤ DD φ + 2 * (R * δ + R * δ) := by
      have I12 : Integrable (fun z : E3 × E3 => density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 +
          (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := I1.add I2
      have := integral_mono (WW_int hF') ((WW_int hF).add (I12.const_mul 2)) fun z => WW_fill hk h z
      refine this.trans ?_
      have e3 : ∫ z, (WW φ z + 2 * (density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 +
          (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2)) ∂((volume : Measure E3).prod volume) = DD φ +
          2 * ((∫ z : E3 × E3, density φ z.1 * (∑ σ, ‖h z.2 σ‖ ^ 2) / dist z.1 z.2 ∂((volume : Measure E3).prod volume)) +
          ∫ z : E3 × E3, (∑ σ, ‖h z.1 σ‖ ^ 2) * density φ z.2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume)) := by
        rw [integral_add (WW_int hF) (I12.const_mul 2), integral_const_mul, integral_add I1 I2]
        rfl
      refine (le_of_eq e3).trans ?_
      linarith
    have R1 : R * δ ≤ ε / 4 := by
      have q1 : (R + 1) * δ = ε / 4 := by rw [hδ]; field_simp
      have q2 : R * δ ≤ (R + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) δ0.le
      linarith
    rw [t1]
    have := mul_le_mul_of_nonneg_left a1 hZ
    linarith
end HE
#print axioms HE.fill
