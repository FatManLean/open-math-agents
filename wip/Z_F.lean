import Z_E
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate InnerProductSpace
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-- inner product on the unit sphere -/
noncomputable def ip (f g : E3 → ℂ) : ℂ := ∫ ω, conj (f ω.1) * g ω.1 ∂sg
/-- squared norm on the unit sphere -/
noncomputable def nq (f : E3 → ℂ) : ℝ := ∫ ω, ‖f ω.1‖ ^ 2 ∂sg

lemma ip_int {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun ω : sphere (0 : E3) 1 => conj (f ω.1) * g ω.1) sg :=
  sg_int (f := fun x => conj (f x) * g x) ((Complex.continuous_conj.comp cf).mul cg)

lemma ip_self (f : E3 → ℂ) : ip f f = (nq f : ℂ) := by
  unfold ip nq
  have h : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h]
  exact integral_ofReal (𝕜 := ℂ)

lemma nq_nn (f : E3 → ℂ) : 0 ≤ nq f := integral_nonneg fun _ => sq_nonneg _

lemma ip_conj (f g : E3 → ℂ) : conj (ip f g) = ip g f := by
  unfold ip
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_mul, Complex.conj_conj]; ring

lemma ip_add_r {f g h : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) : ip f (g + h) = ip f g + ip f h := by
  unfold ip
  rw [← integral_add (ip_int cf cg) (ip_int cf ch)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]; ring

lemma ip_sub_r {f g h : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) : ip f (g - h) = ip f g - ip f h := by
  unfold ip
  rw [← integral_sub (ip_int cf cg) (ip_int cf ch)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply]; ring

lemma ip_add_l {f g h : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) : ip (g + h) f = ip g f + ip h f := by
  rw [← ip_conj f (g + h), ip_add_r cf cg ch, map_add, ip_conj, ip_conj]

lemma ip_smul_r (r : ℂ) (f g : E3 → ℂ) : ip f (r • g) = r * ip f g := by
  unfold ip
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma ip_sum_r {ι : Type*} (s : Finset ι) {f : E3 → ℂ} {g : ι → E3 → ℂ} (cf : Continuous f) (cg : ∀ i, Continuous (g i)) :
    ip f (∑ i ∈ s, g i) = ∑ i ∈ s, ip f (g i) := by
  unfold ip
  rw [← integral_finsetSum _ fun i _ => ip_int cf (cg i)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Finset.sum_apply, Finset.mul_sum]

lemma sph_norm (ω : sphere (0 : E3) 1) : ‖ω.1‖ = 1 := by simp

lemma ip_congr_r {f g g' : E3 → ℂ} (h : ∀ x : E3, ‖x‖ = 1 → g x = g' x) : ip f g = ip f g' := by
  unfold ip
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [h ω.1 (sph_norm ω)]

/-- the restriction to the sphere as an element of `L²` -/
noncomputable def tl (f : E3 → ℂ) (cf : Continuous f) : Lp ℂ 2 sg :=
  ContinuousMap.toLp 2 sg ℂ ⟨fun ω : sphere (0 : E3) 1 => f ω.1, cf.comp continuous_subtype_val⟩

lemma tl_inner {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) : ⟪tl f cf, tl g cg⟫_ℂ = ip f g := by
  unfold tl ip
  rw [ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ContinuousMap.coe_mk]; ring

instance vn_fin (n : ℕ) : Module.Finite ℂ (Vn n) := by
  refine Module.Finite.span_of_finite ℂ ?_
  refine Set.Finite.subset (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).finite_toSet.image
    fun p : ℕ × ℕ × ℕ => mon p.1 p.2.1 p.2.2) ?_
  rintro f ⟨a, b, c, h, rfl⟩
  refine ⟨(a, b, c), ?_, rfl⟩
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

/-- orthogonal projection onto the polynomials of degree at most `n` -/
lemma proj (n : ℕ) {f : E3 → ℂ} (cf : Continuous f) : ∃ g ∈ Vn n, ∀ h ∈ Vn n, ip h (f - g) = 0 := by
  let T : Vn n →ₗ[ℂ] Lp ℂ 2 sg :=
    { toFun := fun g => tl g.1 (vn_cont g.2).continuous
      map_add' := fun g h => by
        unfold tl
        rw [← map_add]
        rfl
      map_smul' := fun r g => by
        unfold tl
        rw [RingHom.id_apply, ← map_smul]
        rfl }
  haveI : FiniteDimensional ℂ (LinearMap.range T) := inferInstance
  haveI : CompleteSpace (LinearMap.range T) := FiniteDimensional.complete ℂ _
  obtain ⟨g, hg⟩ := (LinearMap.range T).starProjection_apply_mem (tl f cf)
  refine ⟨g.1, g.2, fun h hh => ?_⟩
  have o := (LinearMap.range T).sub_starProjection_mem_orthogonal (tl f cf)
  rw [Submodule.mem_orthogonal] at o
  have o1 := o (T ⟨h, hh⟩) ⟨⟨h, hh⟩, rfl⟩
  rw [← hg, inner_sub_right] at o1
  have e1 : ⟪T ⟨h, hh⟩, tl f cf⟫_ℂ = ip h f := tl_inner (vn_cont hh).continuous cf
  have e2 : ⟪T ⟨h, hh⟩, T g⟫_ℂ = ip h g.1 := tl_inner (vn_cont hh).continuous (vn_cont g.2).continuous
  rw [e1, e2] at o1
  rw [ip_sub_r (vn_cont hh).continuous cf (vn_cont g.2).continuous, o1]

lemma lam_symm {m n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Vn m) (hg : g ∈ Vn n) : ip f (Lam g) = ip (Lam f) g := by
  have h1 : ip f (Lam g) = _ := (byparts hf hg).symm
  have h2 : ip g (Lam f) = _ := (byparts hg hf).symm
  rw [← ip_conj g (Lam f), h2, h1, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- the angular Dirichlet form -/
noncomputable def ad (f : E3 → ℂ) : ℝ := ∫ ω, ∑ p, ‖La p f ω.1‖ ^ 2 ∂sg

lemma ad_nn (f : E3 → ℂ) : 0 ≤ ad f := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ad_eq {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : ip f (Lam f) = (ad f : ℂ) := by
  have h1 : ip f (Lam f) = _ := (byparts hf hf).symm
  rw [h1]
  have h : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h, ← Complex.ofReal_sum]
  exact integral_ofReal (𝕜 := ℂ)

/-- splitting of the Dirichlet form -/
lemma ad_split {n : ℕ} {g h : E3 → ℂ} (hg : g ∈ Vn n) (hh : h ∈ Vn n) (o : ip h (Lam g) = 0) : ad (g + h) = ad g + ad h := by
  have cg := (vn_cont hg).continuous
  have ch := (vn_cont hh).continuous
  have cLg := (vn_cont (Lam_mem hg)).continuous
  have cLh := (vn_cont (Lam_mem hh)).continuous
  have o2 : ip g (Lam h) = 0 := by rw [lam_symm hg hh, ← ip_conj, o, map_zero]
  have e1 : Lam (g + h) = Lam g + Lam h := funext fun x => Lam_add hg hh x
  have key : ((ad (g + h) : ℝ) : ℂ) = ((ad g + ad h : ℝ) : ℂ) := by
    rw [← ad_eq (Submodule.add_mem _ hg hh), e1, ip_add_r (cg.add ch) cLg cLh, ip_add_l cLg cg ch, ip_add_l cLh cg ch, o, o2, ad_eq hg, ad_eq hh]
    push_cast; ring
  exact Complex.ofReal_injective key

lemma nq_split {g h : E3 → ℂ} (cg : Continuous g) (ch : Continuous h) (o : ip h g = 0) : nq (g + h) = nq g + nq h := by
  have o2 : ip g h = 0 := by rw [← ip_conj, o, map_zero]
  have key : ((nq (g + h) : ℝ) : ℂ) = ((nq g + nq h : ℝ) : ℂ) := by
    rw [← ip_self, ip_add_r (cg.add ch) cg ch, ip_add_l cg cg ch, ip_add_l ch cg ch, o, o2, ip_self, ip_self]
    push_cast; ring
  exact Complex.ofReal_injective key

/-- **spectral gap**: polynomials orthogonal to degree at most `L` -/
theorem gap_poly (L : ℕ) : ∀ N, ∀ f ∈ Vn N, (∀ h ∈ Vn L, ip h f = 0) → ((L : ℝ) + 1) * (L + 2) * nq f ≤ ad f := by
  intro N
  induction N with
  | zero =>
    intro f hf o
    have h := o f (vn_mono (Nat.zero_le L) hf)
    rw [ip_self] at h
    have h0 : nq f = 0 := by exact_mod_cast h
    rw [h0, mul_zero]; exact ad_nn f
  | succ M ih =>
    intro f hf o
    rcases Nat.lt_or_ge M L with hM | hM
    · have h := o f (vn_mono (by omega) hf)
      rw [ip_self] at h
      have h0 : nq f = 0 := by exact_mod_cast h
      rw [h0, mul_zero]; exact ad_nn f
    have cf := (vn_cont hf).continuous
    obtain ⟨g, hg, pg⟩ := proj M cf
    have cg := (vn_cont hg).continuous
    have hg1 : g ∈ Vn (M + 1) := vn_mono (Nat.le_succ M) hg
    set h := f - g with hh
    have mh : h ∈ Vn (M + 1) := Submodule.sub_mem _ hf hg1
    have ch := (vn_cont mh).continuous
    have fe : f = g + h := by rw [hh]; abel
    have og : ∀ k ∈ Vn L, ip k g = 0 := fun k hk => by
      have h1 := pg k (vn_mono hM hk)
      rw [ip_sub_r (vn_cont hk).continuous cf cg, o k hk, zero_sub, neg_eq_zero] at h1
      exact h1
    have i1 := ih g hg og
    have pl : ∀ k ∈ Vn M, ip h k = 0 := fun k hk => by rw [← ip_conj, pg k hk, map_zero]
    have s1 : ad f = ad g + ad h := by rw [fe]; exact ad_split hg1 mh (pl _ (Lam_mem hg))
    have s2 : nq f = nq g + nq h := by rw [fe]; exact nq_split cg ch (pl g hg)
    obtain ⟨h', mh', eh⟩ := Lam_top mh
    have s3 : ad h = ((M : ℝ) + 1) * (M + 2) * nq h := by
      have e1 : ip h (Lam h) = ip h ((((M : ℂ) + 1) * (M + 2)) • h + h') := ip_congr_r fun x hx => by
        rw [eh x hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have cs : Continuous ((((M : ℂ) + 1) * (M + 2)) • h) := continuous_const.smul ch
      rw [ip_add_r ch cs (vn_cont mh').continuous, pl h' mh', ip_smul_r, ip_self, ad_eq mh, add_zero] at e1
      exact_mod_cast e1
    rw [s1, s2, s3]
    have hML : (L : ℝ) ≤ M := by exact_mod_cast hM
    have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hc : ((L : ℝ) + 1) * (L + 2) ≤ ((M : ℝ) + 1) * (M + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc (nq_nn h)]

/-- an orthonormal family of eigenfunctions that spans the polynomials of degree at most `L` on the sphere -/
structure Harm (L : ℕ) {J : Type} [Fintype J] [DecidableEq J] (Y : J → E3 → ℂ) (la : J → ℝ) : Prop where
  mem : ∀ j, Y j ∈ Vn L
  on : ∀ i j, ip (Y i) (Y j) = if i = j then 1 else 0
  ev : ∀ j x, ‖x‖ = 1 → Lam (Y j) x = la j * Y j x
  sp : ∀ h ∈ Vn L, ∃ c : J → ℂ, ∀ x, ‖x‖ = 1 → h x = ∑ j, c j * Y j x

theorem gap_low {L : ℕ} {J : Type} [Fintype J] [DecidableEq J] {Y : J → E3 → ℂ} {la : J → ℝ} (H : Harm L Y la) {N : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn N) :
    ∑ j, la j * ‖ip (Y j) f‖ ^ 2 + ((L : ℝ) + 1) * (L + 2) * (nq f - ∑ j, ‖ip (Y j) f‖ ^ 2) ≤ ad f := by
  have cY := fun j => (vn_cont (H.mem j)).continuous
  have cf := (vn_cont hf).continuous
  have csm : ∀ (r : J → ℂ) (j : J), Continuous (r j • Y j) := fun r j => continuous_const.smul (cY j)
  set c := fun j => ip (Y j) f with hc
  set g : E3 → ℂ := ∑ j, c j • Y j with hg
  have mg : g ∈ Vn L := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H.mem j)
  have cg := (vn_cont mg).continuous
  have ig : ∀ i, ip (Y i) g = c i := fun i => by
    rw [hg, ip_sum_r _ (cY i) (csm c)]
    simp only [ip_smul_r, H.on, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  set h := f - g with hh
  have mm1 : L ≤ max L N := le_max_left _ _
  have mm2 : N ≤ max L N := le_max_right _ _
  have mg' : g ∈ Vn (max L N) := vn_mono mm1 mg
  have mh : h ∈ Vn (max L N) := Submodule.sub_mem _ (vn_mono mm2 hf) mg'
  have ch := (vn_cont mh).continuous
  have fe : f = g + h := by rw [hh]; abel
  have oh : ∀ i, ip h (Y i) = 0 := fun i => by
    rw [← ip_conj, hh, ip_sub_r (cY i) cf cg, ig i, sub_self, map_zero]
  have oV : ∀ k ∈ Vn L, ip h k = 0 := fun k hk => by
    obtain ⟨d, hd⟩ := H.sp k hk
    have : ip h k = ip h (∑ j, d j • Y j) := ip_congr_r fun x hx => by
      rw [hd x hx, Finset.sum_apply]; rfl
    rw [this, ip_sum_r _ ch (csm d)]
    simp only [ip_smul_r, oh, mul_zero, Finset.sum_const_zero]
  have s1 : ad f = ad g + ad h := by rw [fe]; exact ad_split mg' mh (oV _ (Lam_mem mg))
  have s2 : nq f = nq g + nq h := by rw [fe]; exact nq_split cg ch (oV g mg)
  have i1 := gap_poly L (max L N) h mh fun k hk => by rw [← ip_conj, oV k hk, map_zero]
  have nn : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have gc : ∀ i, ip g (Y i) = conj (c i) := fun i => by rw [← ip_conj, ig]
  have s3 : nq g = ∑ j, ‖c j‖ ^ 2 := by
    have : ((nq g : ℝ) : ℂ) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ip_self]
      nth_rewrite 2 [hg]
      rw [ip_sum_r _ cg (csm c)]
      simp only [ip_smul_r, gc]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, nn]; push_cast; ring
    exact Complex.ofReal_injective this
  have s4 : ad g = ∑ j, la j * ‖c j‖ ^ 2 := by
    have e1 : ip g (Lam g) = ip g (∑ j, (c j * la j) • Y j) := ip_congr_r fun x hx => by
      have lin : ∀ (s : Finset J), Lam (∑ j ∈ s, c j • Y j) x = ∑ j ∈ s, c j * Lam (Y j) x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have := Lam_smul 0 (Submodule.zero_mem (Vn 0)) x
          simpa using this
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            Lam_add (Submodule.smul_mem _ _ (H.mem a)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H.mem j)), ih, Lam_smul _ (H.mem a)]
      rw [hg, lin, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [H.ev j x hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have : ((ad g : ℝ) : ℂ) = ((∑ j, la j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ad_eq mg, e1, ip_sum_r _ cg (csm fun j => c j * la j)]
      simp only [ip_smul_r, gc]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have := nn (c j)
      push_cast at this
      linear_combination (la j : ℂ) * this
    exact Complex.ofReal_injective this
  rw [s1, s2, s3, s4]
  linarith

end HR
#print axioms HR.gap_low
