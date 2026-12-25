import X_F
import X_G
import Y_D
import Y_F
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (h1_smul h1_add h1_zero mul_int sq_int coul_pair hardy)

/-- spinor functions in `H¹`, with their weak gradients -/
def Hsp : Submodule ℂ ((E3 → Fin 2 → ℂ) × (Fin 2 → Fin 3 → E3 → ℂ)) where
  carrier := {a | ∀ σ, IsH1 (fun x => a.1 x σ) (a.2 σ)}
  add_mem' := fun ha hb σ => h1_add (ha σ) (hb σ)
  zero_mem' := fun _ => h1_zero
  smul_mem' := fun c _ ha σ => h1_smul (ha σ) c

abbrev Hs : Type := Hsp

/-- value and gradient -/
def vl (a : Hs) : E3 → Fin 2 → ℂ := a.1.1
def gr (a : Hs) : Fin 2 → Fin 3 → E3 → ℂ := a.1.2
lemma mem (a : Hs) (σ : Fin 2) : IsH1 (fun x => vl a x σ) (gr a σ) := a.2 σ
lemma vl_add (a b : Hs) (x : E3) (σ : Fin 2) : vl (a + b) x σ = vl a x σ + vl b x σ := rfl
lemma vl_smul (c : ℂ) (a : Hs) (x : E3) (σ : Fin 2) : vl (c • a) x σ = c * vl a x σ := rfl
lemma gr_add (a b : Hs) (σ : Fin 2) (α : Fin 3) (x : E3) : gr (a + b) σ α x = gr a σ α x + gr b σ α x := rfl
lemma gr_smul (c : ℂ) (a : Hs) (σ : Fin 2) (α : Fin 3) (x : E3) : gr (c • a) σ α x = c * gr a σ α x := rfl

/-- the overlap -/
noncomputable def Sf : SF Hs :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => ∑ σ, ∫ x, conj (vl a x σ) * vl b x σ)
    (fun a b c => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (mul_int (mem a σ).1 (mem c σ).1) (mul_int (mem b σ).1 (mem c σ).1)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_add, map_add]; ring))
    (fun r a b => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_smul, map_mul]; ring))
    (fun a b c => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (mul_int (mem a σ).1 (mem b σ).1) (mul_int (mem a σ).1 (mem c σ).1)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_add]; ring))
    (fun r a b => by
      rw [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [vl_smul]; ring))
lemma Sf_apply (a b : Hs) : Sf a b = ∑ σ, ∫ x, conj (vl a x σ) * vl b x σ := rfl

lemma nuc_mul {f f' : E3 → ℂ} {g g' : Fin 3 → E3 → ℂ} (h : IsH1 f g) (h' : IsH1 f' g') :
    Integrable fun x => conj (f x) * f' x / (‖x‖ : ℂ) := by
  have hq : MemLp (fun x => f' x / (‖x‖ : ℂ)) 2 := by
    have m : AEStronglyMeasurable (fun x => f' x / (‖x‖ : ℂ)) volume :=
      (h'.1.1.aemeasurable.div (by fun_prop : Measurable fun x : E3 => (‖x‖ : ℂ)).aemeasurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm m).2 ?_
    have := (hardy h' 0).1
    simp only [sub_zero] at this
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_div, Complex.norm_real, norm_norm, div_pow]
  exact (mul_int h.1 hq).congr (Eventually.of_forall fun x => by simp only; ring)

/-- the one-electron integrand -/
noncomputable def hin (Z : ℝ) (a b : Hs) (σ : Fin 2) (x : E3) : ℂ :=
  (∑ α, conj (gr a σ α x) * gr b σ α x) / 2 - Z * (conj (vl a x σ) * vl b x σ / (‖x‖ : ℂ))
lemma hin_int (Z : ℝ) (a b : Hs) (σ : Fin 2) : Integrable (hin Z a b σ) :=
  ((integrable_finsetSum _ fun α _ => mul_int ((mem a σ).2.1 α) ((mem b σ).2.1 α)).div_const 2).sub ((nuc_mul (mem a σ) (mem b σ)).const_mul _)

/-- the one-electron energy form -/
noncomputable def hf (Z : ℝ) : SF Hs :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => ∑ σ, ∫ x, hin Z a b σ x)
    (fun a b c => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (hin_int Z a c σ) (hin_int Z b c σ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hin, vl_add, gr_add, map_add, add_mul, Finset.sum_add_distrib]; ring))
    (fun r a b => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hin, vl_smul, gr_smul, map_mul, mul_assoc, ← Finset.mul_sum]; ring))
    (fun a b c => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_add (hin_int Z a b σ) (hin_int Z a c σ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hin, vl_add, gr_add, mul_add, Finset.sum_add_distrib]; ring))
    (fun r a b => by
      rw [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hin, vl_smul, gr_smul]
      have : ∑ α, conj (gr a σ α x) * (r * gr b σ α x) = r * ∑ α, conj (gr a σ α x) * gr b σ α x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; ring)
lemma hf_apply (Z : ℝ) (a b : Hs) : hf Z a b = ∑ σ, ∫ x, hin Z a b σ x := rfl

/-- pair density -/
noncomputable def pd2 (a b : Hs) (x : E3) : ℂ := ∑ σ, conj (vl a x σ) * vl b x σ
lemma pd2_add_left (a b c : Hs) (x : E3) : pd2 (a + b) c x = pd2 a c x + pd2 b c x := by
  simp only [pd2, vl_add, map_add, add_mul, Finset.sum_add_distrib]
lemma pd2_add_right (a b c : Hs) (x : E3) : pd2 a (b + c) x = pd2 a b x + pd2 a c x := by
  simp only [pd2, vl_add, mul_add, Finset.sum_add_distrib]
lemma pd2_smul_left (r : ℂ) (a b : Hs) (x : E3) : pd2 (r • a) b x = conj r * pd2 a b x := by
  simp only [pd2, vl_smul, map_mul, Finset.mul_sum, mul_assoc]
lemma pd2_smul_right (r : ℂ) (a b : Hs) (x : E3) : pd2 a (r • b) x = r * pd2 a b x := by
  simp only [pd2, vl_smul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma pd2_conj (a b : Hs) (x : E3) : conj (pd2 a b x) = pd2 b a x := by
  simp only [pd2, map_sum, map_mul, Complex.conj_conj]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma pd2_meas (a b : Hs) : AEStronglyMeasurable (pd2 a b) volume := by
  unfold pd2
  exact Finset.aestronglyMeasurable_fun_sum _ fun σ _ => (Complex.continuous_conj.comp_aestronglyMeasurable (mem a σ).1.1).mul (mem b σ).1.1

/-- the two-electron integrand -/
noncomputable def win (a b c d : Hs) (z : E3 × E3) : ℂ := pd2 a b z.1 * pd2 c d z.2 / (dist z.1 z.2 : ℂ)

lemma win_int (a b c d : Hs) : Integrable (win a b c d) PP := by
  have key : ∀ σ τ, Integrable (fun z : E3 × E3 => conj (vl a z.1 σ) * vl b z.1 σ * (conj (vl c z.2 τ) * vl d z.2 τ) / (dist z.1 z.2 : ℂ)) PP := by
    intro σ τ
    have m1 : AEStronglyMeasurable (fun z : E3 × E3 => conj (vl a z.1 σ) * vl b z.1 σ * (conj (vl c z.2 τ) * vl d z.2 τ)) PP :=
      ((Complex.continuous_conj.comp_aestronglyMeasurable (mem a σ).1.1.comp_fst).mul (mem b σ).1.1.comp_fst).mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable (mem c τ).1.1.comp_snd).mul (mem d τ).1.1.comp_snd)
    have m2 : AEStronglyMeasurable (fun z : E3 × E3 => conj (vl a z.1 σ) * vl b z.1 σ * (conj (vl c z.2 τ) * vl d z.2 τ) / (dist z.1 z.2 : ℂ)) PP :=
      (m1.aemeasurable.div (by fun_prop : Measurable fun z : E3 × E3 => (dist z.1 z.2 : ℂ)).aemeasurable).aestronglyMeasurable
    have i1 := (coul_pair (mem a σ).1 (mem c τ)).1
    have i2 := (coul_pair (mem b σ).1 (mem d τ)).1
    refine (i1.add i2).mono m2 (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity), ← add_div]
    refine div_le_div_of_nonneg_right ?_ dist_nonneg
    simp only [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖vl a z.1 σ‖ * ‖vl c z.2 τ‖ - ‖vl b z.1 σ‖ * ‖vl d z.2 τ‖), sq_nonneg (‖vl a z.1 σ‖ * ‖vl c z.2 τ‖ + ‖vl b z.1 σ‖ * ‖vl d z.2 τ‖)]
  have e : win a b c d = fun z => ∑ σ, ∑ τ, conj (vl a z.1 σ) * vl b z.1 σ * (conj (vl c z.2 τ) * vl d z.2 τ) / (dist z.1 z.2 : ℂ) := by
    funext z
    simp only [win, pd2, Finset.sum_mul_sum, Finset.sum_div]
  rw [e]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => key σ τ

noncomputable def wv (a b c d : Hs) : ℂ := ∫ z, win a b c d z ∂PP

lemma wv_add1 (a a' b c d : Hs) : wv (a + a') b c d = wv a b c d + wv a' b c d := by
  unfold wv; rw [← integral_add (win_int _ _ _ _) (win_int _ _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_add_left]; ring)
lemma wv_add2 (a b b' c d : Hs) : wv a (b + b') c d = wv a b c d + wv a b' c d := by
  unfold wv; rw [← integral_add (win_int _ _ _ _) (win_int _ _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_add_right]; ring)
lemma wv_add3 (a b c c' d : Hs) : wv a b (c + c') d = wv a b c d + wv a b c' d := by
  unfold wv; rw [← integral_add (win_int _ _ _ _) (win_int _ _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_add_left]; ring)
lemma wv_add4 (a b c d d' : Hs) : wv a b c (d + d') = wv a b c d + wv a b c d' := by
  unfold wv; rw [← integral_add (win_int _ _ _ _) (win_int _ _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_add_right]; ring)
lemma wv_smul1 (r : ℂ) (a b c d : Hs) : wv (r • a) b c d = conj r * wv a b c d := by
  unfold wv; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_smul_left]; ring)
lemma wv_smul2 (r : ℂ) (a b c d : Hs) : wv a (r • b) c d = r * wv a b c d := by
  unfold wv; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_smul_right]; ring)
lemma wv_smul3 (r : ℂ) (a b c d : Hs) : wv a b (r • c) d = conj r * wv a b c d := by
  unfold wv; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_smul_left]; ring)
lemma wv_smul4 (r : ℂ) (a b c d : Hs) : wv a b c (r • d) = r * wv a b c d := by
  unfold wv; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [win, pd2_smul_right]; ring)

/-- the two-electron form -/
noncomputable def Wf : QF Hs :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun a b => LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun c d => wv a b c d)
      (fun c c' d => wv_add3 a b c c' d) (fun r c d => wv_smul3 r a b c d) (fun c d d' => wv_add4 a b c d d') (fun r c d => wv_smul4 r a b c d))
    (fun a a' b => by ext c d; exact wv_add1 a a' b c d) (fun r a b => by ext c d; exact wv_smul1 r a b c d)
    (fun a b b' => by ext c d; exact wv_add2 a b b' c d) (fun r a b => by ext c d; exact wv_smul2 r a b c d)
lemma Wf_apply (a b c d : Hs) : Wf a b c d = wv a b c d := rfl

lemma Wf_sym : Sym Wf where
  swap := fun a b c d => by
    simp only [Wf_apply]
    unfold wv
    rw [← integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) (win a b c d)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [win, Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm]; ring
  conj' := fun a b c d => by
    simp only [Wf_apply]
    unfold wv
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [win, map_div₀, map_mul, Complex.conj_ofReal, pd2_conj]

lemma Wf_xpos (a b : Hs) : 0 ≤ (Wf a b b a).re := by
  have := coulomb_pd (F := pd2 a b) (pd2_meas a b) ((win_int a b b a).congr (Eventually.of_forall fun z => by
    simp only [win, pd2_conj]))
  simp only [pd2_conj] at this
  exact this

/-- the direct energy of a real combination of densities is nonnegative -/
lemma dir_nonneg {κ : Type} [Fintype κ] (ε : κ → ℝ) (f : κ → Hs) : 0 ≤ dir Wf ε f := by
  let F : E3 → ℂ := fun x => ∑ k, (ε k : ℂ) * pd2 (f k) (f k) x
  have mF : AEStronglyMeasurable F volume := Finset.aestronglyMeasurable_fun_sum _ fun k _ => (pd2_meas (f k) (f k)).const_mul _
  have e : ∀ z : E3 × E3, F z.1 * conj (F z.2) / (dist z.1 z.2 : ℂ) = ∑ k, ∑ l, ((ε k * ε l : ℝ) : ℂ) * win (f k) (f k) (f l) (f l) z := by
    intro z
    simp only [F, map_sum, map_mul, Complex.conj_ofReal, pd2_conj, Finset.sum_mul_sum, Finset.sum_div, win]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by push_cast; ring
  have ii : ∀ k l, Integrable (fun z => ((ε k * ε l : ℝ) : ℂ) * win (f k) (f k) (f l) (f l) z) PP := fun k l => (win_int _ _ _ _).const_mul _
  have hi : Integrable (fun z : E3 × E3 => F z.1 * conj (F z.2) / (dist z.1 z.2 : ℂ)) PP := by
    simp only [e]; exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ii k l
  have := coulomb_pd mF hi
  simp only [e] at this
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ii k l, Complex.re_sum] at this
  refine this.trans (le_of_eq ?_)
  unfold dir
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => ii k l, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, Complex.re_ofReal_mul]; rfl

lemma Sf_herm : Herm Sf := ⟨fun a b => by
  simp only [Sf_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_conj]; ring)⟩
lemma hf_herm (Z : ℝ) : Herm (hf Z) := ⟨fun a b => by
  simp only [hf_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hin, map_sub, map_div₀, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
  congr 2
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring⟩
lemma Sf_self (a : Hs) : (Sf a a).re = ∑ σ, ∫ x, ‖vl a x σ‖ ^ 2 := by
  rw [Sf_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ∀ x, conj (vl a x σ) * vl a x σ = ((‖vl a x σ‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [this]
  rw [integral_complex_ofReal, Complex.ofReal_re]
lemma Sf_pos : Pos Sf := fun a => by
  rw [Sf_self]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem setup {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ℝ) (p : ι → Hs) (core : ι → Prop) [DecidablePred core]
    (op : ∀ i j, Sf (p i) (p j) = if i = j then 1 else 0) : Setup Sf (hf Z) Wf p core :=
  ⟨Sf_herm, Sf_pos, hf_herm Z, Wf_sym, Wf_xpos, op⟩
end HR
#print axioms HR.setup
#print axioms HR.dir_nonneg
