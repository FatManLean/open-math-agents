import Z_X
import Z_L
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### splitting a function on the sphere into low and high degrees -/

lemma c1_seq' {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) :
    ∃ (p : ℕ → E3 → ℂ) (B : ℝ), (∀ n, ∃ N, p n ∈ Vn N) ∧ (∀ n x, ‖x‖ = 1 → ‖p n x‖ ≤ B ∧ ∀ q, ‖La q (p n) x‖ ≤ 2 * B) ∧
      (∀ x, ‖x‖ = 1 → Tendsto (fun n => p n x) atTop (𝓝 (u x)) ∧ ∀ q, Tendsto (fun n => La q (p n) x) atTop (𝓝 (La q u x))) := by
  obtain ⟨R0, hR0⟩ := su.isCompact.isBounded.subset_closedBall (0 : E3)
  set R := max R0 1 with hR
  have R1 : 1 ≤ R := le_max_right _ _
  have sR : tsupport u ⊆ closedBall (0 : E3) R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨p, B, h1, h2, h3⟩ := poly_approx (zero_lt_one.trans_le R1) cu sR
  have hin : ∀ x : E3, ‖x‖ = 1 → x ∈ closedBall (0 : E3) R := fun x hx => by
    rw [mem_closedBall_zero_iff, hx]; exact R1
  refine ⟨p, B, h1, fun n x hx => ⟨(h2 n x (hin x hx)).1, fun q => ?_⟩, fun x hx => ⟨(h3 x (hin x hx)).1, fun q => ?_⟩⟩
  · have b1 : ∀ i : Fin 3, ‖((x i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le x i).trans (le_of_eq hx)
    have b2 := (h2 n x (hin x hx)).2
    have B0 : 0 ≤ B := (norm_nonneg _).trans (b2 0)
    unfold La Lo
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul (b1 (![0, 0, 1] q)) (b2 (![1, 2, 2] q)) (norm_nonneg _) zero_le_one
    have e2 := mul_le_mul (b1 (![1, 2, 2] q)) (b2 (![0, 0, 1] q)) (norm_nonneg _) zero_le_one
    linarith
  · exact ((h3 x (hin x hx)).2 _).const_mul _ |>.sub (((h3 x (hin x hx)).2 _).const_mul _)

/-- integration by parts on the sphere, one factor polynomial -/
lemma byparts1 {N : ℕ} {F u : E3 → ℂ} (hF : F ∈ Vn N) (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) :
    ∑ p, ip (La p F) (La p u) = ip (Lam F) u := by
  obtain ⟨q, B, h1, h2, h3⟩ := c1_seq' cu su
  choose M hM using h1
  have cq := fun n => vn_cont (hM n)
  have cL : ∀ p, Continuous (La p F) := fun p => (vn_cont (La_mem p hF)).continuous
  have eqn : ∀ n, ∑ p, ip (La p F) (La p (q n)) = ip (Lam F) (q n) := fun n => by
    have k1 := vn_mono (le_max_left N (M n)) hF
    have k2 := vn_mono (le_max_right N (M n)) (hM n)
    have b := byparts k1 k2
    rw [lam_symm k1 k2] at b
    rw [← b]
    unfold ip
    rw [← integral_finsetSum _ fun p _ => ip_int (cL p) (La_cont p (cq n))]
  have t1 : ∀ p, Tendsto (fun n => ip (La p F) (La p (q n))) atTop (𝓝 (ip (La p F) (La p u))) := fun p =>
    (sph_lim (fun n => La_cont p (cq n)) (fun n x hx => (h2 n x hx).2 p) fun x hx => (h3 x hx).2 p).2 _ (cL p)
  have t2 : Tendsto (fun n => ip (Lam F) (q n)) atTop (𝓝 (ip (Lam F) u)) :=
    (sph_lim (fun n => (cq n).continuous) (fun n x hx => (h2 n x hx).1) fun x hx => (h3 x hx).1).2 _ (vn_cont (Lam_mem hF)).continuous
  exact tendsto_nhds_unique ((tendsto_finsetSum _ fun p _ => t1 p).congr eqn) t2

lemma nq_congr {f g : E3 → ℂ} (h : ∀ x, ‖x‖ = 1 → f x = g x) : nq f = nq g :=
  integral_congr_ae (Eventually.of_forall fun ω => by simp only [h _ (sph_norm ω)])

lemma nq_add {g h : E3 → ℂ} (cg : Continuous g) (ch : Continuous h) : nq (g + h) = nq g + nq h + 2 * (ip g h).re := by
  have key : ((nq (g + h) : ℝ) : ℂ) = ((nq g + nq h + 2 * (ip g h).re : ℝ) : ℂ) := by
    rw [← ip_self, ip_add_r (cg.add ch) cg ch, ip_add_l cg cg ch, ip_add_l ch cg ch, ip_self, ip_self, ← ip_conj g h]
    have := Complex.add_conj (ip g h)
    push_cast at this ⊢
    linear_combination this
  exact Complex.ofReal_injective key

/-- the part of degree at most `L` -/
noncomputable def lowP (L : ℕ) (f : E3 → ℂ) : E3 → ℂ := ∑ j, ip (Yx L j) f • Yx L j
/-- the rest, cut off away from the sphere -/
noncomputable def hiP (L : ℕ) (f : E3 → ℂ) : E3 → ℂ := f - (fun x => (cu 1 x : ℂ)) * lowP L f

lemma lowP_mem (L : ℕ) (f : E3 → ℂ) : lowP L f ∈ Vn L :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((harm L).mem j)

section
variable {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f)
include cf

lemma cu1_c1 : ContDiff ℝ 1 fun x => (cu 1 x : ℂ) := Complex.ofRealCLM.contDiff.comp (cu_c1 1)

lemma hiP_c1 : ContDiff ℝ 1 (hiP L f) := cf.sub ((Complex.ofRealCLM.contDiff.comp (cu_c1 1)).mul (vn_cont (lowP_mem L f)))

omit cf in
include sf in
lemma hiP_supp : HasCompactSupport (hiP L f) := by
  have h : HasCompactSupport fun x => (cu 1 x : ℂ) := (cu_supp 1).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  exact sf.sub h.mul_right

omit cf in
lemma cu1_near {x : E3} (hx : ‖x‖ = 1) : (fun x => (cu 1 x : ℂ)) =ᶠ[𝓝 x] fun _ => 1 := by
  have : ‖x‖ < 2 := by rw [hx]; norm_num
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds this] with z hz
  have hz' : ‖z‖ < 2 := hz
  have : cu 1 z = 1 := by
    refine chi.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul]
    change ‖(((1 : ℕ) : ℝ) + 1)⁻¹‖ * ‖z‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    push_cast; linarith
  rw [this, Complex.ofReal_one]

omit cf in
lemma hiP_eq {x : E3} (hx : ‖x‖ = 1) : f x = lowP L f x + hiP L f x := by
  have := (cu1_near hx).self_of_nhds
  simp only [hiP, Pi.sub_apply, Pi.mul_apply]
  rw [this]; ring

lemma hiP_La (p : Fin 3) {x : E3} (hx : ‖x‖ = 1) : La p f x = La p (lowP L f) x + La p (hiP L f) x := by
  have cl := vn_cont (lowP_mem L f)
  have ch := hiP_c1 (L := L) cf
  have e : f =ᶠ[𝓝 x] lowP L f + hiP L f := by
    filter_upwards [cu1_near hx] with z hz
    simp only [hiP, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [hz]; ring
  have d : ∀ α, pd f α x = pd (lowP L f + hiP L f) α x := fun α => by unfold pd; rw [e.fderiv_eq]
  have : La p f x = La p (lowP L f + hiP L f) x := by simp only [La, Lo, d]
  rw [this, La_add p cl ch]; rfl

omit cf in
lemma ip_low_j (cf : Continuous f) (i : Jx L) : ip (Yx L i) (lowP L f) = ip (Yx L i) f := by
  have cY := fun j => (vn_cont ((harm L).mem j)).continuous
  unfold lowP
  rw [ip_sum_r _ (cY i) fun j => continuous_const.smul (cY j)]
  simp only [ip_smul_r, (harm L).on i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

include sf in
/-- **splitting into low and high degrees** -/
theorem low_split : nq f = ∑ j, ‖ip (Yx L j) f‖ ^ 2 + nq (hiP L f) ∧ ad f = ∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 + ad (hiP L f) ∧
    (∀ k ∈ Vn L, ip k (hiP L f) = 0) ∧ ((L : ℝ) + 1) * (L + 2) * nq (hiP L f) ≤ ad (hiP L f) := by
  have H := harm L
  have cY := fun j => (vn_cont (H.mem j)).continuous
  have ml := lowP_mem L f
  have cl := vn_cont ml
  have ch := hiP_c1 (L := L) cf
  have sh := hiP_supp (L := L) sf
  have cfc := cf.continuous
  -- orthogonality
  have o1 : ∀ i, ip (Yx L i) (hiP L f) = 0 := fun i => by
    have e : ip (Yx L i) f = ip (Yx L i) (lowP L f + hiP L f) := ip_congr_r fun x hx => hiP_eq hx
    rw [ip_add_r (cY i) cl.continuous ch.continuous, ip_low_j cfc i] at e
    exact (add_eq_left.1 e.symm)
  have o : ∀ k ∈ Vn L, ip k (hiP L f) = 0 := fun k hk => by
    obtain ⟨d, hd⟩ := H.sp k hk
    have e : ip (hiP L f) k = ip (hiP L f) (∑ j, d j • Yx L j) := ip_congr_r fun x hx => by
      rw [hd x hx, Finset.sum_apply]; rfl
    rw [← ip_conj, e, ip_sum_r _ ch.continuous fun j => continuous_const.smul (cY j)]
    simp only [ip_smul_r]
    rw [Finset.sum_eq_zero fun j _ => by rw [← ip_conj, o1 j, map_zero, mul_zero], map_zero]
  have cc : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have nl : nq (lowP L f) = ∑ j, ‖ip (Yx L j) f‖ ^ 2 := by
    have : ((nq (lowP L f) : ℝ) : ℂ) = ((∑ j, ‖ip (Yx L j) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ip_self]
      have e : ip (lowP L f) (lowP L f) = ip (lowP L f) (∑ j, ip (Yx L j) f • Yx L j) := rfl
      rw [e, ip_sum_r _ cl.continuous fun j => continuous_const.smul (cY j), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_smul_r, ← ip_conj, ip_low_j cfc j, cc]
    exact Complex.ofReal_injective this
  refine ⟨?_, ?_, o, ?_⟩
  · rw [nq_congr (g := lowP L f + hiP L f) fun x hx => hiP_eq hx, nq_split cl.continuous ch.continuous (by rw [← ip_conj, o _ ml, map_zero]), nl]
  · have cL1 : ∀ p, Continuous (La p (lowP L f)) := fun p => La_cont p cl
    have cL2 : ∀ p, Continuous (La p (hiP L f)) := fun p => La_cont p ch
    have e1 : ∀ p, nq (La p f) = nq (La p (lowP L f)) + nq (La p (hiP L f)) + 2 * (ip (La p (lowP L f)) (La p (hiP L f))).re := fun p => by
      rw [nq_congr (g := La p (lowP L f) + La p (hiP L f)) fun x hx => hiP_La cf p hx, nq_add (cL1 p) (cL2 p)]
    have z : ∑ p, (ip (La p (lowP L f)) (La p (hiP L f))).re = 0 := by
      have := byparts1 ml ch sh
      rw [o _ (Lam_mem ml)] at this
      rw [← Complex.re_sum, this, Complex.zero_re]
    have al : ad (lowP L f) = ∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 := by
      have : ((ad (lowP L f) : ℝ) : ℂ) = ((∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 : ℝ) : ℂ) := by
        rw [← ad_eq ml]
        have e : ip (lowP L f) (Lam (lowP L f)) = ip (lowP L f) (∑ j, (ip (Yx L j) f * (Lx L j : ℂ)) • Yx L j) := ip_congr_r fun x hx => by
          have h1 : Lam (lowP L f) x = ∑ j, ip (Yx L j) f * Lam (Yx L j) x := by
            have : lowP L f = ∑ j, ip (Yx L j) f • Yx L j := rfl
            rw [this, Lam_sum _ fun j => Submodule.smul_mem _ _ (H.mem j)]
            exact Finset.sum_congr rfl fun j _ => by rw [Lam_smul _ (H.mem j)]; rfl
          rw [h1, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [H.ev j x hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [e, ip_sum_r _ cl.continuous fun j => continuous_const.smul (cY j), Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ip_smul_r, ← ip_conj, ip_low_j cfc j]
        have := cc (ip (Yx L j) f)
        push_cast at this ⊢
        linear_combination (Lx L j : ℂ) * this
      exact Complex.ofReal_injective this
    rw [ad_sum cf, ← al, ad_sum cl, ad_sum ch]
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [z]; ring
  · have g := gap H ch sh
    simp only [o1, norm_zero] at g
    simpa using g
end

end HR

#print axioms HR.low_split
