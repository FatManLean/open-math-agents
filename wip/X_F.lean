import X_E
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE

/-- all components of the family are in `H¹` -/
def Fam {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Prop :=
  ∀ i σ, IsH1 (fun x => φ i x σ) (g i σ)
noncomputable def TT {N : ℕ} (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : ℝ := ∑ i, ∑ σ, kin (g i σ)
noncomputable def AA {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : ℝ := ∑ i, ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖
noncomputable def WW {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (z : E3 × E3) : ℝ :=
  (density φ z.1 * density φ z.2 - ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2) / dist z.1 z.2
noncomputable def DD {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : ℝ :=
  ∫ z, WW φ z ∂((volume : Measure E3).prod volume)

lemma density_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x : E3) : 0 ≤ density φ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma dm_le {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (x y : E3) :
    ∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2 ≤ density φ x * density φ y := by
  have h : ∀ σ τ, ‖densityMatrix φ x σ y τ‖ ^ 2 ≤ (∑ i, ‖φ i x σ‖ ^ 2) * ∑ i, ‖φ i y τ‖ ^ 2 := by
    intro σ τ
    have h1 : ‖densityMatrix φ x σ y τ‖ ≤ ∑ i, ‖φ i x σ‖ * ‖φ i y τ‖ := by
      unfold densityMatrix
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, RCLike.norm_conj]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => h σ τ).trans (le_of_eq ?_)
  unfold density
  rw [Finset.sum_comm (f := fun i σ => ‖φ i x σ‖ ^ 2), Finset.sum_comm (f := fun i σ => ‖φ i y σ‖ ^ 2), Finset.sum_mul_sum]

lemma WW_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (z : E3 × E3) : 0 ≤ WW φ z :=
  div_nonneg (sub_nonneg.2 (dm_le φ _ _)) dist_nonneg

/-- the basic two-electron bound -/
lemma coul_pair {f h : E3 → ℂ} {gh : Fin 3 → E3 → ℂ} (hf : MemLp f 2) (hh : IsH1 h gh) :
    Integrable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) ∧
      ∀ t : ℝ, 0 < t → ∫ z : E3 × E3, ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2 ∂((volume : Measure E3).prod volume) ≤
        (∫ x, ‖f x‖ ^ 2) * (t * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * t)) := by
  have m : AEStronglyMeasurable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
    have m1 : AEMeasurable (fun z : E3 × E3 => ‖f z.1‖ ^ 2) ((volume : Measure E3).prod volume) :=
      (hf.1.comp_fst.norm.aemeasurable).pow_const 2
    have m2 : AEMeasurable (fun z : E3 × E3 => ‖h z.2‖ ^ 2) ((volume : Measure E3).prod volume) :=
      (hh.1.1.comp_snd.norm.aemeasurable).pow_const 2
    exact ((m1.mul m2).div (by fun_prop : Measurable fun z : E3 × E3 => dist z.1 z.2).aemeasurable).aestronglyMeasurable
  have e : ∀ x y : E3, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y = ‖f x‖ ^ 2 * (‖h y‖ ^ 2 / ‖y - x‖) := fun x y => by
    rw [dist_comm, dist_eq_norm, mul_div_assoc]
  have in1 : ∀ x : E3, Integrable fun y => ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := fun x => by
    simp only [e]; exact (coulomb hh x).1.const_mul _
  have in2 : ∀ t : ℝ, 0 < t → ∀ x : E3, ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y ≤
      ‖f x‖ ^ 2 * (t * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * t)) := fun t ht x => by
    simp only [e]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((coulomb hh x).2 t ht) (by positivity)
  have nn : ∀ x : E3, 0 ≤ ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := fun x => integral_nonneg fun _ => by positivity
  have i0 := sq_int hf
  have io : Integrable fun x => ∫ y, ‖f x‖ ^ 2 * ‖h y‖ ^ 2 / dist x y := by
    refine (i0.mul_const (1 * (4 * kin gh) + (∫ x, ‖h x‖ ^ 2) / (4 * 1))).mono m.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (nn x)]
    exact (in2 1 one_pos x).trans (le_abs_self _)
  have I : Integrable (fun z : E3 × E3 => ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
    refine (integrable_prod_iff m).2 ⟨Eventually.of_forall fun x => in1 x, ?_⟩
    refine io.congr (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨I, fun t ht => ?_⟩
  rw [integral_prod _ I, ← integral_mul_const]
  exact integral_mono io (i0.mul_const _) (in2 t ht)

/-- `ρ(x) ρ'(y) / |x-y|` is integrable -/
lemma rho_int {N N' : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {φ' : Fin N' → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    {g' : Fin N' → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (h' : Fam φ' g') :
    Integrable (fun z : E3 × E3 => density φ z.1 * density φ' z.2 / dist z.1 z.2) ((volume : Measure E3).prod volume) := by
  have e : (fun z : E3 × E3 => density φ z.1 * density φ' z.2 / dist z.1 z.2) = fun z => ∑ i, ∑ σ, ∑ j, ∑ τ,
      ‖φ i z.1 σ‖ ^ 2 * ‖φ' j z.2 τ‖ ^ 2 / dist z.1 z.2 := by
    funext z
    unfold density
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun τ _ => (coul_pair (h i σ).1 (h' j τ)).1

lemma WW_meas {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} (h : ∀ i σ, AEStronglyMeasurable (fun x => φ i x σ) volume) :
    AEStronglyMeasurable (WW φ) ((volume : Measure E3).prod volume) := by
  have a1 : ∀ i σ, AEStronglyMeasurable (fun z : E3 × E3 => φ i z.1 σ) ((volume : Measure E3).prod volume) := fun i σ => (h i σ).comp_fst
  have a2 : ∀ i σ, AEStronglyMeasurable (fun z : E3 × E3 => φ i z.2 σ) ((volume : Measure E3).prod volume) := fun i σ => (h i σ).comp_snd
  have b1 : AEMeasurable (fun z : E3 × E3 => density φ z.1) ((volume : Measure E3).prod volume) := by
    unfold density
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun σ _ => (a1 i σ).norm.aemeasurable.pow_const 2
  have b2 : AEMeasurable (fun z : E3 × E3 => density φ z.2) ((volume : Measure E3).prod volume) := by
    unfold density
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun σ _ => (a2 i σ).norm.aemeasurable.pow_const 2
  have b3 : AEMeasurable (fun z : E3 × E3 => ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2) ((volume : Measure E3).prod volume) := by
    refine Finset.aemeasurable_fun_sum _ fun σ _ => Finset.aemeasurable_fun_sum _ fun τ _ => ?_
    have : AEStronglyMeasurable (fun z : E3 × E3 => densityMatrix φ z.1 σ z.2 τ) ((volume : Measure E3).prod volume) := by
      unfold densityMatrix
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (a1 i σ).mul (Complex.continuous_conj.comp_aestronglyMeasurable (a2 i τ))
    exact this.norm.aemeasurable.pow_const 2
  exact (((b1.mul b2).sub b3).div (by fun_prop : Measurable fun z : E3 × E3 => dist z.1 z.2).aemeasurable).aestronglyMeasurable

lemma WW_int {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) :
    Integrable (WW φ) ((volume : Measure E3).prod volume) := by
  refine (rho_int h h).mono (WW_meas fun i σ => (h i σ).1.1) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (WW_nonneg φ z)]
  refine le_trans ?_ (le_abs_self _)
  unfold WW
  refine div_le_div_of_nonneg_right ?_ dist_nonneg
  have : 0 ≤ ∑ σ, ∑ τ, ‖densityMatrix φ z.1 σ z.2 τ‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma nuc_int {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) : Integrable fun x => ‖f x‖ ^ 2 / ‖x‖ := by
  simpa only [sub_zero] using (coulomb h 0).1

theorem energy_eq {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ) :
    hfEnergy Z φ g = TT g / 2 - Z * AA φ + DD φ / 2 := by
  have e1 : ∀ i σ, ∫ x, ((∑ α, ‖g i σ α x‖ ^ 2) / 2 - Z / ‖x‖ * ‖φ i x σ‖ ^ 2) =
      kin (g i σ) / 2 - Z * ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ := by
    intro i σ
    have i1 : Integrable fun x => (∑ α, ‖g i σ α x‖ ^ 2) / 2 :=
      (integrable_finsetSum _ fun α _ => sq_int ((h i σ).2.1 α)).div_const 2
    have i2 : Integrable fun x => Z * (‖φ i x σ‖ ^ 2 / ‖x‖) := (nuc_int (h i σ)).const_mul Z
    have e2 : ∀ x : E3, Z / ‖x‖ * ‖φ i x σ‖ ^ 2 = Z * (‖φ i x σ‖ ^ 2 / ‖x‖) := fun x => by ring
    simp only [e2]
    rw [integral_sub i1 i2, integral_const_mul, integral_div, integral_finsetSum _ fun α _ => sq_int ((h i σ).2.1 α)]
    rfl
  have e3 : ∫ x, (∫ y, (density φ x * density φ y - (∑ σ, ∑ τ, ‖densityMatrix φ x σ y τ‖ ^ 2)) / dist x y) = DD φ :=
    (integral_prod _ (WW_int h)).symm
  unfold hfEnergy
  rw [e3]
  simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  unfold TT AA
  ring

lemma TT_nonneg {N : ℕ} (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : 0 ≤ TT g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => kin_nonneg _
lemma DD_nonneg {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) : 0 ≤ DD φ := integral_nonneg fun z => WW_nonneg φ z

/-! ### Rescaling the orbitals -/

noncomputable def scφ {N : ℕ} (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) : Fin N → E3 → Fin 2 → ℂ :=
  fun i x σ => (m i : ℂ) * φ i x σ
noncomputable def scg {N : ℕ} (m : Fin N → ℝ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) : Fin N → Fin 2 → Fin 3 → E3 → ℂ :=
  fun i σ α x => (m i : ℂ) * g i σ α x

lemma h1_smul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) (c : ℂ) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  refine ⟨h.1.const_mul c, fun α => (h.2.1 α).const_mul c, ?_⟩
  intro ψ hψ hc α
  have := h.2.2 ψ hψ hc α
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, this, mul_neg]

lemma sc_fam {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (m : Fin N → ℝ) :
    Fam (scφ m φ) (scg m g) := fun i σ => h1_smul (h i σ) _

lemma nsq (c : ℝ) (z : ℂ) : ‖(c : ℂ) * z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma TT_sc {N : ℕ} (m : Fin N → ℝ) (g : Fin N → Fin 2 → Fin 3 → E3 → ℂ) :
    TT (scg m g) = ∑ i, m i ^ 2 * ∑ σ, kin (g i σ) := by
  unfold TT
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold kin scg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [nsq]
  rw [integral_const_mul]

lemma AA_sc {N : ℕ} (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) :
    AA (scφ m φ) = ∑ i, m i ^ 2 * ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖ := by
  unfold AA
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold scφ
  simp only [nsq, mul_div_assoc]
  rw [integral_const_mul]

/-- the interaction is affine in the square of each scaling factor, because the self-interaction cancels -/
lemma WW_affine {N : ℕ} (φ : Fin N → E3 → Fin 2 → ℂ) (m m0 m1 : Fin N → ℝ) (k : Fin N) (s : ℝ)
    (hk : m k ^ 2 = s) (h0 : m0 k = 0) (h1 : m1 k = 1) (e0 : ∀ i, i ≠ k → m0 i = m i) (e1 : ∀ i, i ≠ k → m1 i = m i)
    (z : E3 × E3) : WW (scφ m φ) z = (1 - s) * WW (scφ m0 φ) z + s * WW (scφ m1 φ) z := by
  -- split off the orbital `k`
  set ρ : E3 → ℝ := fun x => ∑ i ∈ Finset.univ.erase k, m i ^ 2 * ∑ σ, ‖φ i x σ‖ ^ 2 with hρ
  set r : E3 → ℝ := fun x => ∑ σ, ‖φ k x σ‖ ^ 2 with hr
  set G : Fin 2 → Fin 2 → ℂ := fun σ τ => ∑ i ∈ Finset.univ.erase k, ((m i ^ 2 : ℝ) : ℂ) * (φ i z.1 σ * conj (φ i z.2 τ)) with hG
  set p : Fin 2 → Fin 2 → ℂ := fun σ τ => φ k z.1 σ * conj (φ k z.2 τ) with hp
  have dgen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → ∀ x, density (scφ n φ) x = ρ x + n k ^ 2 * r x := by
    intro n hn x
    unfold density scφ
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [nsq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn i (Finset.ne_of_mem_erase hi)]
  have ggen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → ∀ σ τ,
      densityMatrix (scφ n φ) z.1 σ z.2 τ = G σ τ + ((n k ^ 2 : ℝ) : ℂ) * p σ τ := by
    intro n hn σ τ
    unfold densityMatrix scφ
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hn i (Finset.ne_of_mem_erase hi), map_mul, Complex.conj_ofReal]
      push_cast; ring
    · rw [map_mul, Complex.conj_ofReal]
      push_cast; ring
  have expand : ∀ (c : ℝ) (a b : ℂ), ‖a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + c * (2 * (a * conj b).re) + c ^ 2 * ‖b‖ ^ 2 := by
    intro c a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have self : ∑ σ, ∑ τ, ‖p σ τ‖ ^ 2 = r z.1 * r z.2 := by
    simp only [hp, hr, norm_mul, RCLike.norm_conj, mul_pow, Finset.sum_mul_sum]
  have gen : ∀ n : Fin N → ℝ, (∀ i, i ≠ k → n i = m i) → WW (scφ n φ) z =
      ((ρ z.1 * ρ z.2 - ∑ σ, ∑ τ, ‖G σ τ‖ ^ 2) + n k ^ 2 * (ρ z.1 * r z.2 + r z.1 * ρ z.2 -
        ∑ σ, ∑ τ, 2 * (G σ τ * conj (p σ τ)).re)) / dist z.1 z.2 := by
    intro n hn
    unfold WW
    rw [dgen n hn, dgen n hn]
    simp only [ggen n hn, expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [self]
    congr 1
    ring
  rw [gen m (fun _ _ => rfl), gen m0 e0, gen m1 e1, hk, h0, h1]
  ring

lemma energy_affine {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ)
    (m m0 m1 : Fin N → ℝ) (k : Fin N) (s : ℝ)
    (hk : m k ^ 2 = s) (h0 : m0 k = 0) (h1 : m1 k = 1) (e0 : ∀ i, i ≠ k → m0 i = m i) (e1 : ∀ i, i ≠ k → m1 i = m i) :
    hfEnergy Z (scφ m φ) (scg m g) = (1 - s) * hfEnergy Z (scφ m0 φ) (scg m0 g) + s * hfEnergy Z (scφ m1 φ) (scg m1 g) := by
  rw [energy_eq (sc_fam h m), energy_eq (sc_fam h m0), energy_eq (sc_fam h m1)]
  have hD : DD (scφ m φ) = (1 - s) * DD (scφ m0 φ) + s * DD (scφ m1 φ) := by
    unfold DD
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((WW_int (sc_fam h m0)).const_mul _) ((WW_int (sc_fam h m1)).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun z => WW_affine φ m m0 m1 k s hk h0 h1 e0 e1 z)
  have lin : ∀ q : Fin N → ℝ, ∑ i, m i ^ 2 * q i = (1 - s) * ∑ i, m0 i ^ 2 * q i + s * ∑ i, m1 i ^ 2 * q i := by
    intro q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · rw [hi, hk, h0, h1]; ring
    · rw [e0 i hi, e1 i hi]; ring
  rw [hD, TT_sc, TT_sc, TT_sc, AA_sc, AA_sc, AA_sc, lin, lin fun i => ∑ σ, ∫ x, ‖φ i x σ‖ ^ 2 / ‖x‖]
  ring

/-- rounding occupation numbers in `[0,1]` to `0` or `1` without raising the energy -/
theorem rounding {N : ℕ} {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (h : Fam φ g) (Z : ℝ)
    (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1) :
    ∃ t : Fin N → ℝ, (∀ i, t i = 0 ∨ t i = 1) ∧ hfEnergy Z (scφ t φ) (scg t g) ≤ hfEnergy Z (scφ m φ) (scg m g) := by
  classical
  have key : ∀ S : Finset (Fin N), ∃ t : Fin N → ℝ, (∀ i ∈ S, t i = 0 ∨ t i = 1) ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      hfEnergy Z (scφ t φ) (scg t g) ≤ hfEnergy Z (scφ m φ) (scg m g) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨m, by simp, hm, le_rfl⟩
    | insert k S _ ih =>
      obtain ⟨t, t1, t2, t3⟩ := ih
      set t0' := Function.update t k 0 with ht0
      set t1' := Function.update t k 1 with ht1
      have aff := energy_affine h Z t t0' t1' k (t k ^ 2) rfl (by simp [ht0]) (by simp [ht1])
        (fun i hi => by simp [ht0, hi]) (fun i hi => by simp [ht1, hi])
      have s0 : 0 ≤ t k ^ 2 := by positivity
      have s1 : t k ^ 2 ≤ 1 := pow_le_one₀ (t2 k).1 (t2 k).2
      have good : ∀ c : ℝ, c = 0 ∨ c = 1 → (∀ i ∈ insert k S, Function.update t k c i = 0 ∨ Function.update t k c i = 1) ∧
          ∀ i, 0 ≤ Function.update t k c i ∧ Function.update t k c i ≤ 1 := by
        intro c hc
        refine ⟨fun i hi => ?_, fun i => ?_⟩
        · by_cases hik : i = k
          · subst hik; simpa using hc
          · rw [Function.update_of_ne hik]
            exact t1 i ((Finset.mem_insert.1 hi).resolve_left hik)
        · by_cases hik : i = k
          · subst hik; rcases hc with rfl | rfl <;> simp
          · rw [Function.update_of_ne hik]; exact t2 i
      rcases le_total (hfEnergy Z (scφ t0' φ) (scg t0' g)) (hfEnergy Z (scφ t1' φ) (scg t1' g)) with hle | hle
      · refine ⟨t0', (good 0 (Or.inl rfl)).1, (good 0 (Or.inl rfl)).2, le_trans ?_ t3⟩
        nlinarith
      · refine ⟨t1', (good 1 (Or.inr rfl)).1, (good 1 (Or.inr rfl)).2, le_trans ?_ t3⟩
        nlinarith
  obtain ⟨t, t1, _, t3⟩ := key Finset.univ
  exact ⟨t, fun i => t1 i (Finset.mem_univ i), t3⟩
end HE
#print axioms HE.energy_eq
#print axioms HE.rounding
