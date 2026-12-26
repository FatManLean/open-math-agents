import V_B
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### exchange with an `s` orbital, on a sphere -/

/-- splitting without a support condition -/
theorem low_split2 (L : ℕ) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) : ∃ h : E3 → ℂ, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
    (∀ x, ‖x‖ = 1 → f x = lowP L f x + h x) ∧ nq f = ∑ j, ‖ip (Yx L j) f‖ ^ 2 + nq h ∧ ad f = ∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 + ad h ∧
    (∀ k ∈ Vn L, ip k h = 0) ∧ ((L : ℝ) + 1) * (L + 2) * nq h ≤ ad h := by
  set F : E3 → ℂ := (fun x => (cu 1 x : ℂ)) * f with hF
  have cF : ContDiff ℝ 1 F := (Complex.ofRealCLM.contDiff.comp (cu_c1 1)).mul cf
  have sF : HasCompactSupport F := HasCompactSupport.mul_right ((cu_supp 1).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero)
  have e1 : ∀ x : E3, ‖x‖ = 1 → F =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [cu1_near hx] with z hz
    simp only [hF, Pi.mul_apply]; rw [hz, one_mul]
  have e2 : ∀ x : E3, ‖x‖ = 1 → F x = f x := fun x hx => (e1 x hx).self_of_nhds
  have e3 : ∀ p x, ‖x‖ = 1 → La p F x = La p f x := fun p x hx => by simp only [La, Lo, pd, (e1 x hx).fderiv_eq]
  have n1 : nq F = nq f := nq_congr e2
  have a1 : ad F = ad f := integral_congr_ae (Eventually.of_forall fun ω => by simp only [e3 _ _ (sph_norm ω)])
  have i1 : ∀ Y, ip Y F = ip Y f := fun Y => ip_congr_r e2
  have l1 : lowP L F = lowP L f := by unfold lowP; simp only [i1]
  obtain ⟨s1, s2, o, gp⟩ := low_split (L := L) cF sF
  simp only [n1, a1, i1] at s1 s2
  exact ⟨hiP L F, hiP_c1 cF, hiP_supp sF, fun x hx => by rw [← e2 x hx, hiP_eq (L := L) (f := F) hx, l1], s1, s2, o, gp⟩

/-- the pairing splits accordingly -/
lemma ip_split {L : ℕ} {f φ h k : E3 → ℂ} (ch : Continuous h) (ck : Continuous k)
    (ef : ∀ x, ‖x‖ = 1 → f x = lowP L f x + h x) (eφ : ∀ x, ‖x‖ = 1 → φ x = lowP L φ x + k x) (oh : ∀ q ∈ Vn L, ip q h = 0) (ok : ∀ q ∈ Vn L, ip q k = 0) :
    ip f φ = ∑ j, conj (ip (Yx L j) f) * ip (Yx L j) φ + ip h k := by
  have cY := fun j => (vn_cont ((harm L).mem j)).continuous
  have ml := lowP_mem L f; have mk := lowP_mem L φ
  have cl := (vn_cont ml).continuous; have cm := (vn_cont mk).continuous
  have e1 : ip f φ = ip (lowP L f + h) (lowP L φ + k) :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; rw [ef _ (sph_norm ω), eφ _ (sph_norm ω)])
  have e2 : ip (lowP L f) (lowP L φ) = ∑ j, conj (ip (Yx L j) f) * ip (Yx L j) φ := by
    have a : lowP L f = ∑ j, ip (Yx L j) f • Yx L j := rfl
    have b : lowP L φ = ∑ j, ip (Yx L j) φ • Yx L j := rfl
    rw [a, ip_sum_l _ cm fun j => continuous_const.smul (cY j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ip_conj, ip_smul_r, map_mul, ip_conj, b, ip_sum_r _ (cY i) fun j => continuous_const.smul (cY j)]
    simp only [ip_smul_r, (harm L).on i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e1, ip_add_r (cl.add ch) cm ck, ip_add_l cm cl ch, ip_add_l ck cl ch, e2, ok _ ml, ← ip_conj (lowP L φ) h, oh _ mk, map_zero]
  ring

/-- Young's inequality for a pairing -/
lemma young {x a b κ δ : ℝ} (hδ : 0 < δ) (hx : x ^ 2 ≤ a * b) (ha : 0 ≤ a) (hb : 0 ≤ b) : -(κ ^ 2 / (4 * δ) * a + δ * b) ≤ -(κ * x) := by
  have h1 : 0 ≤ κ ^ 2 / (4 * δ) * a := by positivity
  have h2 : 0 ≤ δ * b := by positivity
  have h3 : (κ * x) ^ 2 ≤ (κ ^ 2 / (4 * δ) * a + δ * b) ^ 2 := by
    have e : 4 * (κ ^ 2 / (4 * δ) * a) * (δ * b) = κ ^ 2 * (a * b) := by field_simp
    nlinarith [sq_nonneg (κ ^ 2 / (4 * δ) * a - δ * b), mul_le_mul_of_nonneg_left hx (sq_nonneg κ)]
  linarith [(abs_le_of_sq_le_sq' h3 (by positivity)).2]

theorem ex_s {f φ : E3 → ℂ} (cf : ContDiff ℝ 1 f) (cφ : ContDiff ℝ 1 φ) {B κ : ℝ} (hB : 0 < B) :
    ∑ j, (B * Lx 1 j * ‖ip (Yx 1 j) φ‖ ^ 2 - κ * (conj (ip (Yx 1 j) f) * ip (Yx 1 j) φ).re) -
      κ ^ 2 / (24 * B) * (nq f - ∑ j, ‖ip (Yx 1 j) f‖ ^ 2) ≤ B * ad φ - κ * (ip f φ).re := by
  obtain ⟨h, ch, _, ef, nf, _, oh, _⟩ := low_split2 1 cf
  obtain ⟨k, ck, _, eφ, _, aφ, ok, gk⟩ := low_split2 1 cφ
  rw [ip_split ch.continuous ck.continuous ef eφ oh ok, Complex.add_re, Complex.re_sum, aφ]
  have y := young (x := (ip h k).re) (κ := κ) (δ := 6 * B) (by positivity)
    (((sq_le_sq' (by linarith [(abs_le.1 (Complex.abs_re_le_norm (ip h k))).1]) (Complex.re_le_norm _))).trans (cs_sph ch.continuous ck.continuous)) (nq_nn h) (nq_nn k)
  have e1 : nq f - ∑ j, ‖ip (Yx 1 j) f‖ ^ 2 = nq h := by rw [nf]; ring
  have e2 : κ ^ 2 / (4 * (6 * B)) = κ ^ 2 / (24 * B) := by ring_nf
  rw [e2] at y
  have g := mul_le_mul_of_nonneg_left gk hB.le
  rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e3 : ∑ j, B * Lx 1 j * ‖ip (Yx 1 j) φ‖ ^ 2 = B * ∑ j, Lx 1 j * ‖ip (Yx 1 j) φ‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  norm_num at g
  nlinarith

end HR

#print axioms HR.ex_s
