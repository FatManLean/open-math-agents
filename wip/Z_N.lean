import Mathlib

/-! Packed polynomials: a polynomial with integer coefficients is stored as its value at powers of two; one multiplication of
natural numbers multiplies two polynomials; one bitwise `and` bounds all coefficients at once. -/

open MvPolynomial

namespace PK

/-! ### digits -/

lemma and_split {w a b a' b' : ℕ} (ha : a < 2 ^ w) (ha' : a' < 2 ^ w) :
    (2 ^ w * b + a) &&& (2 ^ w * b' + a') = 2 ^ w * (b &&& b') + (a &&& a') := by
  have h : a &&& a' < 2 ^ w := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha', Nat.testBit_two_pow_mul_add _ h]
  split_ifs <;> simp [Nat.testBit_and]

/-- value of the digit sequence `c 0, …, c (n-1)` in base `2^w` -/
def dv (w : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * dv w (fun i => c (i + 1)) n + c 0

/-- all digits equal -/
def rep (w m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * rep w m n + m

lemma rep_mul (w m : ℕ) (n : ℕ) : rep w m n * (2 ^ w - 1) = m * (2 ^ (w * n) - 1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (w * n) := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (w * (n + 1)) := Nat.one_le_two_pow
    have e : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by rw [← pow_add]; congr 1; ring
    zify [h1, h2, h3] at ih ⊢
    push_cast [rep, e] at ih ⊢
    linear_combination (2 : ℤ) ^ w * ih

lemma mask {w m h : ℕ} (hm : m < 2 ^ w) (hh : h < 2 ^ w) : ∀ (n : ℕ) (c : ℕ → ℕ), (∀ i < n, c i < 2 ^ w) →
    dv w c n &&& rep w m n = rep w h n → ∀ i < n, c i &&& m = h := by
  intro n
  induction n with
  | zero => intro c _ _ i hi; omega
  | succ n ih =>
    intro c hc e i hi
    have h0 := hc 0 (by omega)
    simp only [dv, rep] at e
    rw [and_split h0 hm] at e
    have k0 : c 0 &&& m < 2 ^ w := lt_of_le_of_lt Nat.and_le_left h0
    have e1 : c 0 &&& m = h := by
      have := congrArg (· % 2 ^ w) e
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt k0, Nat.mod_eq_of_lt hh] using this
    have e2 : dv w (fun i => c (i + 1)) n &&& rep w m n = rep w h n := by
      have := congrArg (· / 2 ^ w) e
      have p : 0 < 2 ^ w := by positivity
      simpa [Nat.mul_add_div p, Nat.div_eq_of_lt k0, Nat.div_eq_of_lt hh] using this
    rcases i with _ | i
    · exact e1
    · exact ih (fun i => c (i + 1)) (fun i hi => hc (i + 1) (by omega)) e2 i (by omega)

/-- the upper bits decide the size -/
lemma top {w q c : ℕ} (hq : q < w) (hc : c < 2 ^ w) (h : c &&& (2 ^ w - 2 ^ q) = 2 ^ (w - 1)) : 2 ^ (w - 1) ≤ c ∧ c < 2 ^ (w - 1) + 2 ^ q := by
  have p : 0 < 2 ^ q := by positivity
  have e0 : 2 ^ w = 2 ^ q * 2 ^ (w - q) := by rw [← pow_add]; congr 1; omega
  have e1 : (2 ^ w - 2 ^ q) >>> q = 2 ^ (w - q) - 1 := by
    rw [Nat.shiftRight_eq_div_pow, e0, show 2 ^ q * 2 ^ (w - q) - 2 ^ q = 2 ^ q * (2 ^ (w - q) - 1) by rw [Nat.mul_sub, mul_one],
      Nat.mul_div_cancel_left _ p]
  have e2 : c >>> q < 2 ^ (w - q) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul p]
    calc c < 2 ^ w := hc
      _ = 2 ^ (w - q) * 2 ^ q := by rw [e0]; ring
  have e3 : 2 ^ (w - 1) = 2 ^ q * 2 ^ (w - 1 - q) := by rw [← pow_add]; congr 1; omega
  have k := congrArg (· >>> q) h
  simp only [Nat.shiftRight_and_distrib, e1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt e2] at k
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, e3, Nat.mul_div_cancel_left _ p] at k
  have d := Nat.div_add_mod c (2 ^ q)
  have m := Nat.mod_lt c p
  rw [k] at d
  constructor
  · rw [e3]; omega
  · rw [e3]; omega

/-- **the check**: if `N` is the value of integer digits of absolute value `< 2^(w-1) - 2^q'` then one `and` shows that all are small -/
theorem small {w q n : ℕ} (hq : q + 1 < w) {c : ℕ → ℤ} (hc : ∀ i < n, |c i| < 2 ^ (w - 1) - 2 ^ q) {N : ℤ}
    (hN : N = ∑ i ∈ Finset.range n, c i * (2 ^ w) ^ i)
    (ck : (N + rep w (2 ^ (w - 1) + 2 ^ q) n).toNat &&& rep w (2 ^ w - 2 ^ (q + 1)) n = rep w (2 ^ (w - 1)) n) :
    ∀ i < n, |c i| ≤ 2 ^ q := by
  set H : ℕ := 2 ^ (w - 1) + 2 ^ q
  have w1 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have q1 : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
  have hH : (H : ℤ) = 2 ^ (w - 1) + 2 ^ q := by simp [H]
  let d : ℕ → ℕ := fun i => (c i + H).toNat
  have hd : ∀ i < n, ((d i : ℕ) : ℤ) = c i + H := fun i hi => by
    have := abs_lt.1 (hc i hi)
    simp only [d]
    rw [Int.toNat_of_nonneg]
    rw [hH]; have : (0 : ℤ) < 2 ^ q := by positivity
    linarith
  have hd' : ∀ i < n, d i < 2 ^ w := fun i hi => by
    have := abs_lt.1 (hc i hi)
    zify; rw [hd i hi, hH, w1]; linarith
  have key : ∀ (n : ℕ) (d : ℕ → ℕ) (c : ℕ → ℤ), (∀ i < n, ((d i : ℕ) : ℤ) = c i + H) →
      ((dv w d n : ℕ) : ℤ) = ∑ i ∈ Finset.range n, c i * (2 ^ w) ^ i + (rep w H n : ℕ) := by
    intro n
    induction n with
    | zero => intro d c _; simp [dv, rep]
    | succ n ih =>
      intro d c h
      rw [Finset.sum_range_succ', dv, rep]
      push_cast
      rw [ih (fun i => d (i + 1)) (fun i => c (i + 1)) (fun i hi => h (i + 1) (by omega)), h 0 (by omega)]
      simp only [pow_succ, pow_zero, mul_one]
      rw [mul_add, Finset.mul_sum]
      have : ∑ i ∈ Finset.range n, (2 : ℤ) ^ w * (c (i + 1) * (2 ^ w) ^ i) = ∑ i ∈ Finset.range n, c (i + 1) * ((2 ^ w) ^ i * 2 ^ w) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
  have eN : (N + rep w H n).toNat = dv w d n := by
    have := key n d c hd
    rw [hN, ← this, Int.toNat_natCast]
  rw [eN] at ck
  have two : 2 ^ (q + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p1 : 0 < 2 ^ (q + 1) := by positivity
  have hm := mask (w := w) (m := 2 ^ w - 2 ^ (q + 1)) (h := 2 ^ (w - 1)) (by have : 0 < 2 ^ w := by positivity
                                                                        omega)
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) n d hd' ck
  intro i hi
  obtain ⟨a, b⟩ := top (by omega : q + 1 < w) (hd' i hi) (hm i hi)
  have a' : (2 : ℤ) ^ (w - 1) ≤ d i := by exact_mod_cast a
  have b' : (d i : ℤ) < 2 ^ (w - 1) + 2 ^ (q + 1) := by exact_mod_cast b
  rw [hd i hi, hH] at a' b'
  rw [abs_le]
  constructor <;> linarith

/-! ### polynomials -/

/-- polynomials in four variables: two real variables and two index variables -/
abbrev Q := MvPolynomial (Fin 4) ℤ

/-- sum of the absolute values of the coefficients -/
noncomputable def n1 (P : Q) : ℕ := ∑ e ∈ P.support, (P.coeff e).natAbs

lemma n1_of_subset (P : Q) {s : Finset (Fin 4 →₀ ℕ)} (h : P.support ⊆ s) : n1 P = ∑ e ∈ s, (P.coeff e).natAbs :=
  Finset.sum_subset h fun e _ he => by simp [notMem_support_iff.1 he]

lemma n1_add (P R : Q) : n1 (P + R) ≤ n1 P + n1 R := by
  classical
  have hs := support_add (p := P) (q := R)
  rw [n1_of_subset (P + R) hs, n1_of_subset P Finset.subset_union_left, n1_of_subset R Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

lemma n1_sum {ι : Type*} (s : Finset ι) (P : ι → Q) : n1 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, n1 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n1]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (n1_add _ _).trans (by omega)

lemma n1_monomial (e : Fin 4 →₀ ℕ) (a : ℤ) : n1 (monomial e a) ≤ a.natAbs := by
  classical
  rw [n1_of_subset _ (support_monomial_subset (a := a) (s := e))]
  simp

lemma n1_mul (P R : Q) : n1 (P * R) ≤ n1 P * n1 R := by
  classical
  have e : P * R = ∑ a ∈ P.support, ∑ b ∈ R.support, monomial (a + b) (P.coeff a * R.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum R, Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e, n1, n1, Finset.sum_mul_sum] 
  refine (n1_sum _ _).trans (Finset.sum_le_sum fun a _ => (n1_sum _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  exact (n1_monomial _ _).trans (by rw [Int.natAbs_mul])

lemma coeff_le_n1 (P : Q) (e : Fin 4 →₀ ℕ) : (P.coeff e).natAbs ≤ n1 P := by
  classical
  by_cases h : e ∈ P.support
  · exact Finset.single_le_sum (f := fun e => (P.coeff e).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.1 h]

end PK

#print axioms PK.small
#print axioms PK.n1_mul
