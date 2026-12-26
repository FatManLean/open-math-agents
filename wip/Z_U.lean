import Z_T
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### the addition theorem as a bound -/

/-- a rotational derivative stays in the same degree -/
lemma La_expand {L : ℕ} (p : Fin 3) (j : Jx L) {x : E3} (hx : ‖x‖ = 1) :
    La p (Yx L j) x = ∑ i, (if i.1 = j.1 then ip (Yx L i) (La p (Yx L j)) else 0) * Yx L i x := by
  have H := harm L
  have ml : La p (Yx L j) ∈ Vn L := La_mem p (H.mem j)
  obtain ⟨c, hc⟩ := H.sp _ ml
  have cY : ∀ i, Continuous (Yx L i) := fun i => (vn_cont (H.mem i)).continuous
  have ci : ∀ i, c i = ip (Yx L i) (La p (Yx L j)) := fun i => by
    rw [ip_congr_r (g' := ∑ k, c k • Yx L k) (fun x hx => by rw [hc x hx, Finset.sum_apply]; rfl),
      ip_sum_r _ (cY i) (fun k => continuous_const.smul (cY k))]
    simp only [ip_smul_r, H.on, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- integration by parts of one rotational derivative
  have skew : ∀ i k : Jx L, ip (Yx L i) (La p (Yx L k)) = -conj (ip (Yx L k) (La p (Yx L i))) := fun i k => by
    have r := rot p (vn_mul (conj_mem (H.mem i)) (H.mem k))
    rw [La_mul p (vn_cont (conj_mem (H.mem i))) (vn_cont (H.mem k)), La_conj p (vn_cont (H.mem i))] at r
    have i1 := vn_int (vn_mul (conj_mem (La_mem p (H.mem i))) (H.mem k))
    have i2 := vn_int (vn_mul (conj_mem (H.mem i)) (La_mem p (H.mem k)))
    have s := integral_add i1 i2
    have r' : ip (La p (Yx L i)) (Yx L k) + ip (Yx L i) (La p (Yx L k)) = 0 := s.symm.trans r
    rw [ip_conj]; linear_combination r'
  have low : ∀ i k : Jx L, i.1.1 < k.1.1 → ip (Yx L k) (La p (Yx L i)) = 0 := fun i k h =>
    ip_low (H.mem k) (l := k.1.1) (fun x hx => by rw [H.ev k x hx, Lx]; push_cast; ring) i.1.1 h _ (La_mem p (Yx_mem L i))
  rw [hc x hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [ci i]
  · have h' : i.1.1 ≠ j.1.1 := fun k => h (Fin.ext k)
    rw [ci i]
    rcases lt_or_gt_of_ne h' with g | g
    · rw [skew i j, low i j g]; simp
    · rw [low j i g]

/-- sum of squares over one degree -/
noncomputable def Sq (L : ℕ) (l : Fin (L + 1)) : E3 → ℂ := ∑ j : Fin (l.1 + 1) ⊕ Fin l.1, (fun x => conj (Yx L ⟨l, j⟩ x)) * Yx L ⟨l, j⟩

lemma Sq_mem (L : ℕ) (l : Fin (L + 1)) : Sq L l ∈ Vn (L + L) :=
  Submodule.sum_mem _ fun j _ => vn_mul (conj_mem ((harm L).mem _)) ((harm L).mem _)

lemma La_Sq (L : ℕ) (l : Fin (L + 1)) (p : Fin 3) {x : E3} (hx : ‖x‖ = 1) : La p (Sq L l) x = 0 := by
  have H := harm L
  have c1 : ∀ j : Jx L, ContDiff ℝ 1 (Yx L j) := fun j => vn_cont (H.mem j)
  have c2 : ∀ j : Jx L, ContDiff ℝ 1 (fun x => conj (Yx L j x)) := fun j => vn_cont (conj_mem (H.mem j))
  have sm : ∀ (s : Finset (Fin (l.1 + 1) ⊕ Fin l.1)), La p (∑ j ∈ s, (fun x => conj (Yx L ⟨l, j⟩ x)) * Yx L ⟨l, j⟩) x =
      ∑ j ∈ s, (conj (La p (Yx L ⟨l, j⟩) x) * Yx L ⟨l, j⟩ x + conj (Yx L ⟨l, j⟩ x) * La p (Yx L ⟨l, j⟩) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : La p (0 : E3 → ℂ) x = 0 := by
        have := La_smul p (0 : ℂ) (c1 ⟨l, Sum.inl ⟨0, by omega⟩⟩)
        rw [zero_smul, zero_smul] at this; rw [this]; rfl
      simpa using this
    | insert a s ha ih =>
      have cs : ContDiff ℝ 1 (∑ j ∈ s, (fun x => conj (Yx L ⟨l, j⟩ x)) * Yx L ⟨l, j⟩) :=
        vn_cont (n := L + L) (Submodule.sum_mem _ fun j _ => vn_mul (conj_mem (H.mem _)) (H.mem _))
      rw [Finset.sum_insert ha, Finset.sum_insert ha, La_add p ((c2 _).mul (c1 _)) cs, Pi.add_apply, ih, La_mul p (c2 _) (c1 _), La_conj p (c1 _)]
      rfl
  rw [Sq, sm]
  -- the matrix of the rotational derivative
  set a : (Fin (l.1 + 1) ⊕ Fin l.1) → (Fin (l.1 + 1) ⊕ Fin l.1) → ℂ := fun i j => ip (Yx L ⟨l, i⟩) (La p (Yx L ⟨l, j⟩)) with ha
  have ex : ∀ j, La p (Yx L ⟨l, j⟩) x = ∑ i, a i j * Yx L ⟨l, i⟩ x := fun j => by
    rw [La_expand p ⟨l, j⟩ hx, Fintype.sum_sigma, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · exact Finset.sum_congr rfl fun i _ => by rw [if_pos rfl]
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ => by rw [if_neg hk, zero_mul]
  have skew : ∀ i j, conj (a i j) = -a j i := fun i j => by
    have r := rot p (vn_mul (conj_mem (H.mem ⟨l, j⟩)) (H.mem ⟨l, i⟩))
    rw [La_mul p (vn_cont (conj_mem (H.mem _))) (vn_cont (H.mem _)), La_conj p (vn_cont (H.mem _))] at r
    have i1 := vn_int (vn_mul (conj_mem (La_mem p (H.mem ⟨l, j⟩))) (H.mem ⟨l, i⟩))
    have i2 := vn_int (vn_mul (conj_mem (H.mem ⟨l, j⟩)) (La_mem p (H.mem ⟨l, i⟩)))
    have r' : ip (La p (Yx L ⟨l, j⟩)) (Yx L ⟨l, i⟩) + ip (Yx L ⟨l, j⟩) (La p (Yx L ⟨l, i⟩)) = 0 := (integral_add i1 i2).symm.trans r
    simp only [ha]; rw [ip_conj]; linear_combination r'
  simp only [ex, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, skew]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => conj (Yx L ⟨l, j⟩ x) * (a i j * Yx L ⟨l, i⟩ x)), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

lemma sph_zero {f : E3 → ℂ} (cf : Continuous f) (h : nq f = 0) {x : E3} (hx : ‖x‖ = 1) : f x = 0 := by
  have c : Continuous fun ω : sphere (0 : E3) 1 => ‖f ω.1‖ ^ 2 := ((cf.comp continuous_subtype_val).norm).pow 2
  have i : Integrable (fun ω : sphere (0 : E3) 1 => ‖f ω.1‖ ^ 2) sg := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i).1 h
  have b := (c.ae_eq_iff_eq sg continuous_const).1 a
  have := congrFun b ⟨x, by simpa using hx⟩
  simpa using this

/-- **bound of the harmonics** -/
theorem Yx_sup (L : ℕ) (j : Jx L) {x : E3} (hx : ‖x‖ = 1) : ‖Yx L j x‖ ^ 2 ≤ (2 * j.1.1 + 1) / (4 * Real.pi) := by
  obtain ⟨l, j⟩ := j
  have H := harm L
  have mS := Sq_mem L l
  have cS := (vn_cont mS).continuous
  -- the mean
  set c : ℂ := ((2 * l.1 + 1 : ℝ) / (4 * Real.pi) : ℝ) with hc
  have mc : (c • (1 : E3 → ℂ)) ∈ Vn (L + L) := Submodule.smul_mem _ _ (one_mem _)
  have c1 : ∫ ω : sphere (0 : E3) 1, (1 : ℂ) ∂sg = ((4 * Real.pi : ℝ) : ℂ) := by
    have := mon_int 0 0 0
    rw [sI_zero] at this
    rw [← this]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mon])
  have iS : ∫ ω, Sq L l ω.1 ∂sg = ((2 * l.1 + 1 : ℝ) : ℂ) := by
    have e : ∀ ω : sphere (0 : E3) 1, Sq L l ω.1 = ∑ j : Fin (l.1 + 1) ⊕ Fin l.1, conj (Yx L ⟨l, j⟩ ω.1) * Yx L ⟨l, j⟩ ω.1 := fun ω => by
      rw [Sq, Finset.sum_apply]; rfl
    simp only [e]
    rw [integral_finsetSum _ fun j _ => vn_int (vn_mul (conj_mem (H.mem ⟨l, j⟩)) (H.mem ⟨l, j⟩))]
    have o : ∀ j : Fin (l.1 + 1) ⊕ Fin l.1, ∫ ω, conj (Yx L ⟨l, j⟩ ω.1) * Yx L ⟨l, j⟩ ω.1 ∂sg = 1 := fun j => by
      have := H.on ⟨l, j⟩ ⟨l, j⟩
      rw [if_pos rfl] at this; exact this
    simp only [o, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  set f := Sq L l - c • (1 : E3 → ℂ) with hf
  have mf : f ∈ Vn (L + L) := Submodule.sub_mem _ mS mc
  have cf := (vn_cont mf).continuous
  have o1 : ip 1 f = 0 := by
    have : ip 1 f = (∫ ω, Sq L l ω.1 ∂sg) - c * ∫ ω : sphere (0 : E3) 1, (1 : ℂ) ∂sg := by
      rw [← integral_const_mul, ← integral_sub (sg_int cS) ((sg_int (f := fun _ => (1 : ℂ)) continuous_const).const_mul c)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp [hf])
    rw [this, iS, c1, hc]
    have := Real.pi_ne_zero
    norm_cast
    field_simp; ring
  have o : ∀ h ∈ Vn 0, ip h f = 0 := fun h hh => by
    refine Submodule.span_induction (p := fun h _ => ip h f = 0) ?_ (by simp [ip]) ?_ ?_ hh
    · rintro _ ⟨a, b, c, h, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      rw [← o1]; congr 1; funext x; simp [mon]
    · intro g h hg hh h1 h2
      rw [ip_add_l cf (vn_cont hg).continuous (vn_cont hh).continuous, h1, h2, add_zero]
    · intro r g _ h
      rw [← ip_conj, ip_smul_r, map_mul, ip_conj, h, mul_zero]
  have g := gap_poly 0 (L + L) f mf o
  have ad0 : ad f = 0 := by
    have z : ∀ ω : sphere (0 : E3) 1, ∑ p, ‖La p f ω.1‖ ^ 2 = 0 := fun ω => Finset.sum_eq_zero fun p _ => by
      have e1 : La p f ω.1 = La p (Sq L l) ω.1 - c * La p (1 : E3 → ℂ) ω.1 := by
        have ho : ContDiff ℝ 1 ((-c) • (1 : E3 → ℂ)) := contDiff_const.smul contDiff_const
        have : f = Sq L l + (-c) • (1 : E3 → ℂ) := by rw [hf, neg_smul, sub_eq_add_neg]
        rw [this, La_add p (vn_cont mS) ho, La_smul p _ contDiff_const]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have e2 : La p (1 : E3 → ℂ) ω.1 = 0 := by
        have h : ∀ α, pd (1 : E3 → ℂ) α ω.1 = 0 := fun α => by
          unfold pd; rw [show (1 : E3 → ℂ) = fun _ => 1 from rfl]; simp
        simp [La, Lo, h]
      rw [e1, e2, La_Sq L l p (sphn ω)]; simp
    unfold ad
    simp only [z, integral_zero]
  have n0 : nq f = 0 := by
    have := nq_nn f
    rw [ad0] at g; norm_num at g; linarith
  have k := sph_zero cf n0 hx
  have v : Sq L l x = c := by
    have : f x = Sq L l x - c := by simp [hf]
    rw [this] at k; exact sub_eq_zero.1 k
  have r : ((∑ j : Fin (l.1 + 1) ⊕ Fin l.1, ‖Yx L ⟨l, j⟩ x‖ ^ 2 : ℝ) : ℂ) = c := by
    rw [← v, Sq, Finset.sum_apply]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.mul_apply]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have r' : ∑ j : Fin (l.1 + 1) ⊕ Fin l.1, ‖Yx L ⟨l, j⟩ x‖ ^ 2 = (2 * l.1 + 1 : ℝ) / (4 * Real.pi) := by exact_mod_cast r
  rw [← r']
  exact Finset.single_le_sum (f := fun j => ‖Yx L ⟨l, j⟩ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end HR

#print axioms HR.Yx_sup
