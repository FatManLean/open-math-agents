import X_J
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HE
variable {N : ℕ}

/-- the interaction energy is lower semicontinuous under almost everywhere convergence -/
lemma DD_fatou {φn : ℕ → Fin N → E3 → Fin 2 → ℂ} {gn : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hn : ∀ n, Fam (φn n) (gn n))
    {φ : Fin N → E3 → Fin 2 → ℂ} {g : Fin N → Fin 2 → Fin 3 → E3 → ℂ} (hF : Fam φ g)
    (ae : ∀ i σ, ∀ᵐ x, Tendsto (fun n => φn n i x σ) atTop (𝓝 (φ i x σ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, DD φ ≤ DD (φn n) + ε := by
  by_cases hs : DD φ ≤ ε
  · exact Eventually.of_forall fun n => by have := DD_nonneg (φn n); linarith
  have hs' := not_le.1 hs
  have aall : ∀ᵐ x, ∀ i σ, Tendsto (fun n => φn n i x σ) atTop (𝓝 (φ i x σ)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; exact ae i
  have lim : ∀ᵐ z ∂((volume : Measure E3).prod volume), Tendsto (fun n => ENNReal.ofReal (WW (φn n) z)) atTop
      (𝓝 (ENNReal.ofReal (WW φ z))) := by
    have p1 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, Tendsto (fun n => φn n i z.1 σ) atTop (𝓝 (φ i z.1 σ)) :=
      Measure.quasiMeasurePreserving_fst.ae aall
    have p2 : ∀ᵐ z : E3 × E3 ∂((volume : Measure E3).prod volume), ∀ i σ, Tendsto (fun n => φn n i z.2 σ) atTop (𝓝 (φ i z.2 σ)) :=
      Measure.quasiMeasurePreserving_snd.ae aall
    filter_upwards [p1, p2] with z h1 h2
    refine ENNReal.tendsto_ofReal ?_
    have d1 : Tendsto (fun n => density (φn n) z.1) atTop (𝓝 (density φ z.1)) := by
      unfold density
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => (h1 i σ).norm.pow 2
    have d2 : Tendsto (fun n => density (φn n) z.2) atTop (𝓝 (density φ z.2)) := by
      unfold density
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => (h2 i σ).norm.pow 2
    have d3 : ∀ σ τ, Tendsto (fun n => densityMatrix (φn n) z.1 σ z.2 τ) atTop (𝓝 (densityMatrix φ z.1 σ z.2 τ)) := by
      intro σ τ
      unfold densityMatrix
      exact tendsto_finsetSum _ fun i _ => (h1 i σ).mul ((Complex.continuous_conj.tendsto _).comp (h2 i τ))
    unfold WW
    exact ((d1.mul d2).sub (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => (d3 σ τ).norm.pow 2)).div_const _
  have eq : ∀ {ψ : Fin N → E3 → Fin 2 → ℂ} {γ : Fin N → Fin 2 → Fin 3 → E3 → ℂ}, Fam ψ γ →
      ENNReal.ofReal (DD ψ) = ∫⁻ z, ENNReal.ofReal (WW ψ z) ∂((volume : Measure E3).prod volume) := fun h =>
    ofReal_integral_eq_lintegral_ofReal (WW_int h) (Eventually.of_forall fun z => WW_nonneg _ z)
  have fat : ENNReal.ofReal (DD φ) ≤ liminf (fun n => ENNReal.ofReal (DD (φn n))) atTop := by
    calc ENNReal.ofReal (DD φ) = ∫⁻ z, ENNReal.ofReal (WW φ z) ∂((volume : Measure E3).prod volume) := eq hF
      _ = ∫⁻ z, liminf (fun n => ENNReal.ofReal (WW (φn n) z)) atTop ∂((volume : Measure E3).prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [lim] with z hz
          exact hz.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (WW (φn n) z) ∂((volume : Measure E3).prod volume)) atTop :=
          lintegral_liminf_le' fun n => (WW_int (hn n)).1.aemeasurable.ennreal_ofReal
      _ = _ := by simp only [eq (hn _)]
  have lt : ENNReal.ofReal (DD φ - ε) < ENNReal.ofReal (DD φ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf (lt.trans_le fat)] with n h
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h
  linarith

lemma Wk.sum {ι : Type*} [Fintype ι] {u : ι → ℕ → E3 → ℂ} {v : ι → E3 → ℂ} (hu : ∀ i n, MemLp (u i n) 2) (hv : ∀ i, MemLp (v i) 2)
    (h : ∀ i, Wk (u i) (v i)) (c : ι → ℂ) : Wk (fun n x => ∑ i, c i * u i n x) fun x => ∑ i, c i * v i x := by
  intro q hq
  have e : ∀ w : ι → E3 → ℂ, (∀ i, MemLp (w i) 2) → ∫ x, conj (q x) * ∑ i, c i * w i x = ∑ i, c i * ∫ x, conj (q x) * w i x := by
    intro w hw
    have e1 : ∀ x, conj (q x) * ∑ i, c i * w i x = ∑ i, c i * (conj (q x) * w i x) := by
      intro x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => (mul_int hq (hw i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [e v hv]
  refine (tendsto_finsetSum Finset.univ fun i _ => (h i q hq).const_mul (c i)).congr fun n => ?_
  exact (e (fun i => u i n) fun i => hu i n).symm

lemma ip_sc (m m' : Fin N → ℝ) (φ φ' : Fin N → E3 → Fin 2 → ℂ) (i j : Fin N) :
    ip (scφ m φ i) (scφ m' φ' j) = (m i * m' j : ℝ) * ip (φ i) (φ' j) := by
  unfold ip scφ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  push_cast; ring

lemma nr_sc (m : Fin N → ℝ) (φ : Fin N → E3 → Fin 2 → ℂ) (i : Fin N) : nr (scφ m φ i) = m i ^ 2 * nr (φ i) := by
  unfold nr scφ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [nsq]
  rw [integral_const_mul]

/-- a minimising sequence has a limit with no larger energy, after rotation an orthogonal family with norms at most one -/
theorem limit_family {Z : ℝ} (hZ : 1 ≤ Z) {φ : ℕ → Fin N → E3 → Fin 2 → ℂ} {g : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ}
    (had : ∀ n, IsAdmissible (φ n) (g n)) {E0 E : ℝ} (hb : ∀ n, hfEnergy Z (φ n) (g n) ≤ E0)
    (ht : Tendsto (fun n => hfEnergy Z (φ n) (g n)) atTop (𝓝 E)) :
    ∃ (ψ : Fin N → E3 → Fin 2 → ℂ) (γ : Fin N → Fin 2 → Fin 3 → E3 → ℂ), Fam ψ γ ∧ (∀ i j, i ≠ j → ip (ψ i) (ψ j) = 0) ∧
      (∀ i, nr (ψ i) ≤ 1) ∧ hfEnergy Z ψ γ ≤ E := by
  have hF : ∀ n, Fam (φ n) (g n) := fun n => ((admissible_iff _ _).1 (had n)).1
  have ho : ∀ n i j, ip (φ n i) (φ n j) = if i = j then 1 else 0 := fun n => ((admissible_iff _ _).1 (had n)).2
  have n1 : ∀ n i, nr (φ n i) = 1 := by
    intro n i
    have := ho n i i
    rw [ip_nr, if_pos rfl] at this
    exact_mod_cast this
  set C : ℝ := max 1 (4 * (E0 + 4 * Z ^ 2 * N)) with hC
  have c0 : ∀ (p : Fin N × Fin 2) n, ∫ x, ‖φ n p.1 x p.2‖ ^ 2 ≤ C := by
    intro p n
    have : ∫ x, ‖φ n p.1 x p.2‖ ^ 2 ≤ nr (φ n p.1) :=
      Finset.single_le_sum (f := fun σ => ∫ x, ‖φ n p.1 x σ‖ ^ 2) (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ p.2)
    rw [n1] at this
    exact this.trans (le_max_left _ _)
  have c1 : ∀ (p : Fin N × Fin 2) n, kin (g n p.1 p.2) ≤ C := by
    intro p n
    have h1 : kin (g n p.1 p.2) ≤ TT (g n) := by
      unfold TT
      refine (Finset.single_le_sum (f := fun σ => kin (g n p.1 σ)) (fun _ _ => kin_nonneg _) (Finset.mem_univ p.2)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ σ, kin (g n i σ)) (fun _ _ => Finset.sum_nonneg fun _ _ => kin_nonneg _) (Finset.mem_univ p.1)
    have h2 := energy_lower (hF n) hZ (n1 n)
    have h3 := hb n
    refine le_trans ?_ (le_max_right _ _)
    linarith
  obtain ⟨k, v, w, hk, hH, wv, ww, ae, nuc⟩ := compactness (ι := Fin N × Fin 2) (fun p n x => φ n p.1 x p.2) (fun p n => g n p.1 p.2)
    (fun p n => hF n p.1 p.2) C c0 c1
  set v' : Fin N → E3 → Fin 2 → ℂ := fun i x σ => v (i, σ) x with hv'
  set w' : Fin N → Fin 2 → Fin 3 → E3 → ℂ := fun i σ => w (i, σ) with hw'
  have hFv : Fam v' w' := fun i σ => hH (i, σ)
  -- the limit has energy at most `E`
  have hE : hfEnergy Z v' w' ≤ E := by
    have hs := ht.comp hk.tendsto_atTop
    set τ : ℕ → ℝ := fun n => ∑ i, ∑ σ, ∑ α, (2 * (∫ x, conj (w' i σ α x) * g (k n) i σ α x).re - ∫ x, ‖w' i σ α x‖ ^ 2) with hτ
    have t1 : ∀ n, τ n ≤ TT (g (k n)) := fun n => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun α _ =>
      sq_lower ((hFv i σ).2.1 α) ((hF (k n) i σ).2.1 α)
    have t2 : Tendsto τ atTop (𝓝 (TT w')) := by
      have : TT w' = ∑ i, ∑ σ, ∑ α, (2 * (∫ x, conj (w' i σ α x) * w' i σ α x).re - ∫ x, ‖w' i σ α x‖ ^ 2) := by
        unfold TT kin
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
        have e : ∫ x, conj (w' i σ α x) * w' i σ α x = ((∫ x, ‖w' i σ α x‖ ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [e, Complex.ofReal_re]; ring
      rw [this]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun α _ => ?_
      exact (((Complex.continuous_re.tendsto _).comp (ww (i, σ) α _ ((hFv i σ).2.1 α))).const_mul 2).sub_const _
    have a2 : Tendsto (fun n => AA (φ (k n))) atTop (𝓝 (AA v')) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => nuc (i, σ)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have dd := DD_fatou (fun n => hF (k n)) hFv (fun i σ => ae (i, σ)) hε
    have lower : Tendsto (fun n => τ n / 2 - Z * AA (φ (k n)) + (DD v' - ε) / 2) atTop (𝓝 (TT w' / 2 - Z * AA v' + (DD v' - ε) / 2)) :=
      ((t2.div_const 2).sub (a2.const_mul Z)).add_const _
    have fin : TT w' / 2 - Z * AA v' + (DD v' - ε) / 2 ≤ E := by
      refine le_of_tendsto_of_tendsto lower hs ?_
      filter_upwards [dd] with n hn
      simp only [Function.comp]
      rw [energy_eq (hF (k n))]
      have := t1 n
      linarith
    rw [energy_eq hFv]
    linarith
  -- rotate
  obtain ⟨U, u1, u2, u3⟩ := diagonalise v' fun i σ => (hFv i σ).1
  refine ⟨rφ U v', rg U w', rot_fam hFv U, u3, fun i => ?_, (le_of_eq (rot_energy u1 hFv Z)).trans hE⟩
  set a := rφ U v' i with ha
  have ma : ∀ σ, MemLp (fun x => a x σ) 2 := fun σ => (rot_fam hFv U i σ).1
  have nb : ∀ n, nr (rφ U (φ (k n)) i) = 1 := by
    intro n
    have h1 := ip_rot (fun i σ => (hF (k n) i σ).1) (fun i σ => (hF (k n) i σ).1) U U i i
    simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [u2 i i, if_pos rfl, ip_nr] at h1
    exact_mod_cast h1
  have low : ∀ n, 2 * (ip a (rφ U (φ (k n)) i)).re - nr a ≤ 1 := by
    intro n
    rw [← nb n]
    unfold ip nr
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun σ _ => sq_lower (ma σ) (rot_fam (hF (k n)) U i σ).1
  have tl : Tendsto (fun n => ip a (rφ U (φ (k n)) i)) atTop (𝓝 (ip a a)) := by
    unfold ip
    refine tendsto_finsetSum _ fun σ _ => ?_
    exact Wk.sum (fun j n => (hF (k n) j σ).1) (fun j => (hFv j σ).1) (fun j => wv (j, σ)) (fun j => U i j) _ (ma σ)
  have tl2 := (((Complex.continuous_re.tendsto _).comp tl).const_mul 2).sub_const (nr a)
  have := le_of_tendsto' tl2 low
  rw [ip_nr, Complex.ofReal_re] at this
  linarith

/-- strict binding gives a minimiser -/
theorem binding (M : ℕ) (Z a b : ℝ) (hM : 1 ≤ M) (hZ : Z = (M : ℝ)) (hab : a < b)
    (hup : ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧ hfEnergy Z φ g ≤ a)
    (hlow : ∀ (φ : Fin M → E3 → Fin 2 → ℂ) (g : Fin M → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g → b ≤ hfEnergy Z φ g) :
    ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧
      ∀ (φ' : Fin (M + 1) → E3 → Fin 2 → ℂ) (g' : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ),
        IsAdmissible φ' g' → hfEnergy Z φ g ≤ hfEnergy Z φ' g' := by
  classical
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact_mod_cast hM
  set S : Set ℝ := {E | ∃ (φ : Fin (M + 1) → E3 → Fin 2 → ℂ) (g : Fin (M + 1) → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible φ g ∧ hfEnergy Z φ g = E} with hS
  obtain ⟨φa, ga, ha1, ha2⟩ := hup
  have hne : S.Nonempty := ⟨_, φa, ga, ha1, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨-(4 * Z ^ 2 * (M + 1 : ℕ)), ?_⟩
    rintro E ⟨φ, g, h, rfl⟩
    obtain ⟨hF, ho⟩ := (admissible_iff _ _).1 h
    have n1 : ∀ i, nr (φ i) = 1 := fun i => by
      have := ho i i
      rw [ip_nr, if_pos rfl] at this
      exact_mod_cast this
    have := energy_lower hF hZ1 n1
    have := TT_nonneg g
    linarith
  obtain ⟨u, hanti, htend, hmem⟩ := exists_seq_tendsto_sInf hne hbd
  choose φ g had hen using hmem
  obtain ⟨ψ, γ, hF, horth, hnr, hE⟩ := limit_family (Z := Z) hZ1 had (E0 := u 0) (E := sInf S)
    (fun n => by rw [hen]; exact hanti (Nat.zero_le n)) (by simpa only [hen] using htend)
  -- normalised orbitals and occupation numbers
  set s : Fin (M + 1) → ℝ := fun i => if nr (ψ i) = 0 then 1 else √(nr (ψ i)) with hs
  have s0 : ∀ i, 0 < s i := by
    intro i; simp only [hs]
    split_ifs with h
    · exact one_pos
    · exact Real.sqrt_pos.2 (lt_of_le_of_ne (nr_nonneg _) (Ne.symm h))
  have s1 : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
    intro i
    refine ⟨(s0 i).le, ?_⟩
    simp only [hs]
    split_ifs with h
    · exact le_rfl
    · exact Real.sqrt_le_one.2 (hnr i)
  set f := scφ (fun i => (s i)⁻¹) ψ with hf
  set gf := scg (fun i => (s i)⁻¹) γ with hgf
  have hFf : Fam f gf := sc_fam hF _
  have back1 : scφ s f = ψ := by
    funext i x σ
    simp only [hf, scφ]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (s0 i).ne']; simp
  have back2 : scg s gf = γ := by
    funext i σ α x
    simp only [hgf, scg]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (s0 i).ne']; simp
  have nf : ∀ i, nr (f i) = 0 ∨ nr (f i) = 1 := by
    intro i
    rw [hf, nr_sc]
    simp only [hs]
    split_ifs with h
    · left; rw [h, mul_zero]
    · right
      rw [inv_pow, Real.sq_sqrt (nr_nonneg _), inv_mul_cancel₀ h]
  obtain ⟨t, t1, t2⟩ := rounding hFf Z s s1
  rw [back1, back2] at t2
  set χ := scφ t f with hχ
  set gχ := scg t gf with hgχ
  have hFχ : Fam χ gχ := sc_fam hFf _
  have nχ : ∀ i, nr (χ i) = 0 ∨ nr (χ i) = 1 := by
    intro i
    rw [hχ, nr_sc]
    rcases t1 i with h | h <;> rcases nf i with h' | h' <;> rw [h, h'] <;> simp
  have oχ : ∀ i j, i ≠ j → ip (χ i) (χ j) = 0 := by
    intro i j hij
    rw [hχ, ip_sc, hf, ip_sc, horth i j hij, mul_zero, mul_zero]
  set m : Fin (M + 1) → ℝ := fun i => if nr (χ i) = 0 then 0 else 1 with hm
  have hm01 : ∀ i, m i = 1 ∨ (m i = 0 ∧ nr (χ i) = 0) := by
    intro i; simp only [hm]
    split_ifs with h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl rfl
  have drop := drop_zero hFχ Z m hm01
  have hFm : Fam (scφ m χ) (scg m gχ) := sc_fam hFχ m
  have tot : hfEnergy Z (scφ m χ) (scg m gχ) ≤ sInf S := drop.trans (t2.trans hE)
  have om : ∀ i j, i ≠ j → ip (scφ m χ i) (scφ m χ j) = 0 := fun i j hij => by rw [ip_sc, oχ i j hij, mul_zero]
  have nm : ∀ i, m i ≠ 0 → ip (scφ m χ i) (scφ m χ i) = 1 := by
    intro i hi
    have h1 : m i = 1 := by rcases hm01 i with h | h; exacts [h, absurd h.1 hi]
    have h2 : nr (χ i) = 1 := by
      rcases nχ i with h | h
      · exfalso; apply hi; simp only [hm]; rw [if_pos h]
      · exact h
    rw [ip_nr, nr_sc, h1, h2]; simp
  by_cases hall : ∀ i, m i ≠ 0
  · refine ⟨scφ m χ, scg m gχ, (admissible_iff _ _).2 ⟨hFm, fun i j => ?_⟩, fun φ' g' h' => tot.trans (csInf_le hbd ⟨φ', g', h', rfl⟩)⟩
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; exact nm i (hall i)
    · rw [if_neg hij]; exact om i j hij
  · exfalso
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    set S0 : Finset (Fin (M + 1)) := Finset.univ.filter fun i => m i = 0 with hS0
    have hc : 0 < S0.card := Finset.card_pos.2 ⟨k, by simp [hS0, hk]⟩
    obtain ⟨n, hn⟩ : ∃ n, S0.card = n + 1 := ⟨S0.card - 1, by omega⟩
    have hbE := with_hole (M := M) (by linarith) hlow n (scφ m χ) (scg m gχ) S0 hn hFm
      (fun i hi => by
        have h0 : m i = 0 := by simpa [hS0] using hi
        refine ⟨fun x σ => ?_, fun σ α x => ?_⟩
        · unfold scφ; rw [h0]; simp
        · unfold scg; rw [h0]; simp)
      (fun i hi => nm i (by simpa [hS0] using hi)) om
    have := csInf_le hbd (show hfEnergy Z φa ga ∈ S from ⟨φa, ga, ha1, rfl⟩)
    linarith
end HE

theorem H1 : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H1 := by
  intro M N Z a b hM hN hZ hab hup hlow
  subst hN
  exact HE.binding M Z a b hM hZ hab hup hlow
#print axioms H1
