import Z_N

/-! Packed matrices of polynomials: semantics of the kernel computation. -/

open MvPolynomial

namespace PK

/-- slot layout: `w` bits per slot, `d i` slots in direction `i` -/
structure Lay where
  w : ℕ
  d : Fin 4 → ℕ

/-- strides -/
def Lay.st (R : Lay) : Fin 4 → ℕ := ![1, R.d 0, R.d 0 * R.d 1, R.d 0 * R.d 1 * R.d 2]

/-- the integer that stores a polynomial -/
noncomputable def Lay.ev (R : Lay) : Q →+* ℤ := MvPolynomial.eval fun i => (2 : ℤ) ^ (R.w * R.st i)

/-- `N` stores `P`, with degree bounds `D` and coefficient norm at most `K` -/
structure Good (R : Lay) (P : Q) (N : ℤ) (D : Fin 4 → ℕ) (K : ℕ) : Prop where
  val : R.ev P = N
  deg : ∀ e ∈ P.support, ∀ i, e i ≤ D i
  nrm : n1 P ≤ K

namespace Good
variable {R : Lay} {P P' : Q} {N N' : ℤ} {D D' : Fin 4 → ℕ} {K K' : ℕ}

lemma add (h : Good R P N D K) (h' : Good R P' N' D' K') : Good R (P + P') (N + N') (fun i => max (D i) (D' i)) (K + K') where
  val := by rw [map_add, h.val, h'.val]
  deg := fun e he i => by
    classical
    rcases Finset.mem_union.1 (support_add he) with k | k
    · exact (h.deg e k i).trans (le_max_left _ _)
    · exact (h'.deg e k i).trans (le_max_right _ _)
  nrm := (n1_add _ _).trans (add_le_add h.nrm h'.nrm)

lemma mul (h : Good R P N D K) (h' : Good R P' N' D' K') : Good R (P * P') (N * N') (fun i => D i + D' i) (K * K') where
  val := by rw [map_mul, h.val, h'.val]
  deg := fun e he i => by
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P P' he)
    exact add_le_add (h.deg a ha i) (h'.deg b hb i)
  nrm := (n1_mul _ _).trans (Nat.mul_le_mul h.nrm h'.nrm)

lemma smul (c : ℤ) (h : Good R P N D K) : Good R (C c * P) (c * N) D (c.natAbs * K) where
  val := by rw [map_mul, h.val, Lay.ev, eval_C]
  deg := fun e he i => h.deg e (by
    rw [mem_support_iff, coeff_C_mul] at he
    exact mem_support_iff.2 (right_ne_zero_of_mul he)) i
  nrm := by
    classical
    have hs : (C c * P).support ⊆ P.support := fun e he => by
      rw [mem_support_iff, coeff_C_mul] at he
      exact mem_support_iff.2 (right_ne_zero_of_mul he)
    rw [n1_of_subset _ hs]
    simp only [coeff_C_mul, Int.natAbs_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ h.nrm

lemma mono (h : Good R P N D K) (hD : ∀ i, D i ≤ D' i) (hK : K ≤ K') : Good R P N D' K' :=
  ⟨h.val, fun e he i => (h.deg e he i).trans (hD i), h.nrm.trans hK⟩

end Good

/-! ### reading the coefficients -/

/-- slot number of an exponent -/
def Lay.code (R : Lay) (e : Fin 4 → ℕ) : ℕ := e 0 + R.d 0 * (e 1 + R.d 1 * (e 2 + R.d 2 * e 3))

/-- number of slots -/
def Lay.size (R : Lay) : ℕ := R.d 0 * (R.d 1 * (R.d 2 * R.d 3))

lemma code_lt {R : Lay} {e : Fin 4 → ℕ} (h : ∀ i, e i < R.d i) : R.code e < R.size := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold Lay.code Lay.size
  have a2 : e 2 + R.d 2 * e 3 + 1 ≤ R.d 2 * R.d 3 := by
    calc e 2 + R.d 2 * e 3 + 1 ≤ R.d 2 + R.d 2 * e 3 := by omega
      _ = R.d 2 * (e 3 + 1) := by ring
      _ ≤ R.d 2 * R.d 3 := Nat.mul_le_mul_left _ h3
  have a1 : e 1 + R.d 1 * (e 2 + R.d 2 * e 3) + 1 ≤ R.d 1 * (R.d 2 * R.d 3) := by
    calc e 1 + R.d 1 * (e 2 + R.d 2 * e 3) + 1 ≤ R.d 1 + R.d 1 * (e 2 + R.d 2 * e 3) := by omega
      _ = R.d 1 * (e 2 + R.d 2 * e 3 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ a2
  calc e 0 + R.d 0 * (e 1 + R.d 1 * (e 2 + R.d 2 * e 3)) < R.d 0 + R.d 0 * (e 1 + R.d 1 * (e 2 + R.d 2 * e 3)) := by omega
    _ = R.d 0 * (e 1 + R.d 1 * (e 2 + R.d 2 * e 3) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a1

lemma pair_inj {d a b a' b' : ℕ} (h : a < d) (h' : a' < d) (e : a + d * b = a' + d * b') : a = a' ∧ b = b' := by
  have p : 0 < d := by omega
  have m := congrArg (· % d) e
  have q := congrArg (· / d) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at m
  simp only [Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', zero_add] at q
  exact ⟨m, q⟩

lemma code_inj {R : Lay} {e f : Fin 4 → ℕ} (he : ∀ i, e i < R.d i) (hf : ∀ i, f i < R.d i) (h : R.code e = R.code f) : e = f := by
  obtain ⟨a0, h⟩ := pair_inj (he 0) (hf 0) h
  obtain ⟨a1, h⟩ := pair_inj (he 1) (hf 1) h
  obtain ⟨a2, a3⟩ := pair_inj (he 2) (hf 2) h
  funext i; fin_cases i <;> assumption

lemma ev_monomial (R : Lay) (e : Fin 4 →₀ ℕ) (a : ℤ) : R.ev (monomial e a) = a * (2 ^ R.w) ^ R.code e := by
  rw [Lay.ev, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  congr 1
  simp only [Fin.prod_univ_four, Lay.st, Lay.code, ← pow_mul, ← pow_add]
  congr 1
  simp
  ring

/-- **reading**: one `and` bounds every coefficient of a stored polynomial -/
theorem Good.small {R : Lay} {P : Q} {N : ℤ} {D : Fin 4 → ℕ} {K q : ℕ} (h : Good R P N D K) (hD : ∀ i, D i < R.d i)
    (hq : q + 1 < R.w) (hK : K + 2 ^ q < 2 ^ (R.w - 1))
    (ck : (N + rep R.w (2 ^ (R.w - 1) + 2 ^ q) R.size).toNat &&& rep R.w (2 ^ R.w - 2 ^ (q + 1)) R.size = rep R.w (2 ^ (R.w - 1)) R.size)
    (e : Fin 4 →₀ ℕ) : |P.coeff e| ≤ 2 ^ q := by
  classical
  have lt : ∀ e ∈ P.support, ∀ i, e i < R.d i := fun e he i => (h.deg e he i).trans_lt (hD i)
  have inj : Set.InjOn (fun e : Fin 4 →₀ ℕ => R.code e) P.support := fun a ha b hb k =>
    DFunLike.coe_injective (code_inj (lt a ha) (lt b hb) k)
  -- coefficient sequence
  let c : ℕ → ℤ := fun i => ∑ e ∈ P.support with R.code e = i, P.coeff e
  have cs : ∀ e ∈ P.support, c (R.code e) = P.coeff e := fun e he => by
    simp only [c]
    rw [Finset.sum_eq_single_of_mem e (by simp [he])]
    intro b hb hbe
    rw [Finset.mem_filter] at hb
    exact absurd (inj hb.1 he hb.2) hbe
  have c0 : ∀ i, (∀ e ∈ P.support, R.code e ≠ i) → c i = 0 := fun i hi => by
    simp only [c]
    rw [Finset.filter_eq_empty_iff.2 fun e he => hi e he, Finset.sum_empty]
  have cb : ∀ i, |c i| ≤ K := fun i => by
    by_cases k : ∃ e ∈ P.support, R.code e = i
    · obtain ⟨e, he, rfl⟩ := k
      rw [cs e he, Int.abs_eq_natAbs]
      exact_mod_cast (coeff_le_n1 P e).trans h.nrm
    · push_neg at k
      rw [c0 i k]; simp
  have sN : N = ∑ i ∈ Finset.range R.size, c i * (2 ^ R.w) ^ i := by
    rw [← h.val]
    conv_lhs => rw [as_sum P, map_sum]
    simp only [ev_monomial, c, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij' (fun e _ => (⟨R.code e, e⟩ : Σ _ : ℕ, Fin 4 →₀ ℕ)) (fun p _ => p.2) ?_ ?_ ?_ ?_ ?_)
    · intro e he; simp [he, mem_support_iff.1 he, code_lt (lt e he)]
    · intro p hp; simp at hp ⊢; exact hp.2.1
    · intro e _; rfl
    · rintro ⟨i, e⟩ hp; simp at hp ⊢; exact hp.2.2
    · intro e _; rfl
  have k := PK.small hq (c := c) (fun i _ => (cb i).trans_lt (by
    have : ((K : ℤ) + 2 ^ q) < 2 ^ (R.w - 1) := by exact_mod_cast hK
    linarith)) sN ck
  by_cases he : e ∈ P.support
  · rw [← cs e he]; exact k _ (code_lt (lt e he))
  · rw [notMem_support_iff.1 he]; simp

/-- the value of a polynomial with small coefficients on the unit box -/
lemma eval_le {P : Q} {D : Fin 4 → ℕ} (deg : ∀ e ∈ P.support, ∀ i, e i ≤ D i) {δ : ℝ} (h : ∀ e, |((P.coeff e : ℤ) : ℝ)| ≤ δ) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |eval₂ (Int.castRingHom ℝ) x P| ≤ (∏ i, (D i + 1) : ℕ) * δ := by
  classical
  have d0 : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  rw [eval₂_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ e ∈ P.support, |(Int.castRingHom ℝ) (P.coeff e) * ∏ i, x i ^ e i| ≤ δ := fun e _ => by
    rw [abs_mul, Finset.abs_prod]
    have : ∏ i, |x i ^ e i| ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
    calc _ ≤ δ * 1 := mul_le_mul (h e) this (Finset.prod_nonneg fun _ _ => abs_nonneg _) d0
      _ = δ := mul_one δ
  refine (Finset.sum_le_sum t).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ d0
  norm_cast
  have sub : P.support.image (fun e : Fin 4 →₀ ℕ => (e : Fin 4 → ℕ)) ⊆ Fintype.piFinset fun i => Finset.range (D i + 1) := fun f hf => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (deg e he i))
  calc P.support.card = (P.support.image (fun e : Fin 4 →₀ ℕ => (e : Fin 4 → ℕ))).card := (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = _ := by simp

end PK

#print axioms PK.Good.small
#print axioms PK.eval_le
