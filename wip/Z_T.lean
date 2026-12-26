import Z_S
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)
open Polynomial (derivative)

/-! ### the family `Yx` spans all polynomials on the sphere -/

/-- functions that agree on the sphere with a combination of the family -/
def Sp (L : ℕ) (h : E3 → ℂ) : Prop := ∃ c : Jx L → ℂ, ∀ x, ‖x‖ = 1 → h x = ∑ j, c j * Yx L j x

lemma Sp.add {L : ℕ} {f g : E3 → ℂ} (hf : Sp L f) (hg : Sp L g) : Sp L (f + g) := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨d, hd⟩ := hg
  exact ⟨c + d, fun x hx => by rw [Pi.add_apply, hc x hx, hd x hx, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply]; ring⟩

lemma Sp.smul {L : ℕ} (r : ℂ) {f : E3 → ℂ} (hf : Sp L f) : Sp L (r • f) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨r • c, fun x hx => by rw [Pi.smul_apply, hc x hx, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

lemma Sp.zero (L : ℕ) : Sp L 0 := ⟨0, fun x _ => by simp⟩

lemma Sp.sum {L : ℕ} {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} (h : ∀ i ∈ s, Sp L (f i)) : Sp L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sp.zero L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Sp.congr {L : ℕ} {f g : E3 → ℂ} (hf : Sp L f) (h : ∀ x, ‖x‖ = 1 → g x = f x) : Sp L g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun x hx => (h x hx).trans (hc x hx)⟩

lemma Sp.single {L : ℕ} (j : Jx L) : Sp L (Yx L j) := by
  classical
  exact ⟨fun i => if i = j then 1 else 0, fun x _ => by simp⟩

lemma nc_pos {m l : ℕ} (h : m ≤ l) : 0 < Real.sqrt (2 * Real.pi * Im m (Pd m l) (Pd m l)) :=
  Real.sqrt_pos.2 (mul_pos (by positivity) (Im_pos (Pd_ne h)))

lemma yf_Yp {m l : ℕ} (h : m ≤ l) : yf m (Pd m l) = ((Real.sqrt (2 * Real.pi * Im m (Pd m l) (Pd m l)) : ℝ) : ℂ) • Yp m l := by
  rw [Yp, smul_smul]
  have := (nc_pos h).ne'
  rw [← Complex.ofReal_mul, mul_one_div_cancel this, Complex.ofReal_one, one_smul]

lemma Sp_yf {L m : ℕ} {q : Polynomial ℝ} (h : m + q.natDegree ≤ L) : Sp L (yf m q) ∧ Sp L (fun x => conj (yf m q x)) := by
  obtain ⟨c, hc⟩ := Pd_span m q.natDegree q le_rfl
  have e : ∀ x, yf m q x = ∑ k ∈ Finset.range (q.natDegree + 1), (c k : ℂ) * yf m (Pd m (m + k)) x := fun x => by
    conv_lhs => rw [hc]
    simp only [yf, zp, Pi.mul_apply, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have one : ∀ k ∈ Finset.range (q.natDegree + 1), Sp L (yf m (Pd m (m + k))) ∧ Sp L (fun x => conj (yf m (Pd m (m + k)) x)) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have hl : m + k < L + 1 := by omega
    have a : Sp L (Yp m (m + k)) := Sp.single (L := L) ⟨⟨m + k, hl⟩, Sum.inl ⟨m, by simp⟩⟩
    have b : Sp L (fun x => conj (Yp m (m + k) x)) := by
      rcases m with _ | m
      · refine a.congr fun x _ => ?_
        simp only [Yp, yf, zp, Pi.smul_apply, Pi.mul_apply, pow_zero, Pi.one_apply, smul_eq_mul, map_mul, map_one, Complex.conj_ofReal]
      · exact Sp.single (L := L) ⟨⟨m + 1 + k, hl⟩, Sum.inr ⟨m, by simp; omega⟩⟩
    have y := yf_Yp (by omega : m ≤ m + k)
    constructor
    · rw [y]; exact a.smul _
    · refine (b.smul ((Real.sqrt (2 * Real.pi * Im m (Pd m (m + k)) (Pd m (m + k))) : ℝ) : ℂ)).congr fun x _ => ?_
      rw [y]; simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  constructor
  · refine (Sp.sum _ fun k hk => ((one k hk).1).smul (c k : ℂ)).congr fun x _ => ?_
    rw [e x, Finset.sum_apply]; rfl
  · refine (Sp.sum _ fun k hk => ((one k hk).2).smul (c k : ℂ)).congr fun x _ => ?_
    rw [e x, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- products of `w`, its conjugate and the third coordinate -/
noncomputable def wm (i j k : ℕ) (x : E3) : ℂ := ww x ^ i * conj (ww x) ^ j * xc 2 x ^ k

lemma ww_norm {x : E3} (hx : ‖x‖ = 1) : ww x * conj (ww x) = 1 - xc 2 x ^ 2 := by
  have s := sph_sq hx
  simp only [ww, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [xc] at s ⊢
  linear_combination s - (x 1 : ℂ) ^ 2 * Complex.I_sq

lemma Sp_wm {L i j k : ℕ} (h : i + j + k ≤ L) : Sp L (wm i j k) := by
  have dq : ∀ n, ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n * Polynomial.X ^ k).natDegree ≤ 2 * n + k := fun n => by
    refine Polynomial.natDegree_mul_le.trans ?_
    have a : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have b := Polynomial.natDegree_pow_le (p := (1 - Polynomial.X ^ 2 : Polynomial ℝ)) (n := n)
    have c := Polynomial.natDegree_X_pow_le (R := ℝ) k
    have : n * (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ n * 2 := Nat.mul_le_mul_left _ a
    omega
  have ev : ∀ n x, zp ((1 - Polynomial.X ^ 2) ^ n * Polynomial.X ^ k) x = (1 - xc 2 x ^ 2) ^ n * xc 2 x ^ k := fun n x => by
    simp only [zp, xc, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    push_cast; ring
  rcases le_total j i with hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    refine (Sp_yf (L := L) (m := m) (q := (1 - Polynomial.X ^ 2) ^ j * Polynomial.X ^ k) (by have := dq j; omega)).1.congr fun x hx => ?_
    rw [yf, Pi.mul_apply, Pi.pow_apply, ev, wm, ← ww_norm hx, mul_pow, pow_add]; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    refine (Sp_yf (L := L) (m := m) (q := (1 - Polynomial.X ^ 2) ^ i * Polynomial.X ^ k) (by have := dq i; omega)).2.congr fun x hx => ?_
    have r : conj (zp ((1 - Polynomial.X ^ 2) ^ i * Polynomial.X ^ k) x) = zp ((1 - Polynomial.X ^ 2) ^ i * Polynomial.X ^ k) x := by
      simp only [zp, Complex.conj_ofReal]
    rw [yf, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, r, ev, wm, ← ww_norm hx, mul_pow, pow_add]; ring

/-- combinations of `wm i j k` with `i + j + k ≤ n` -/
noncomputable def Wn (n : ℕ) : Submodule ℂ (E3 → ℂ) := Submodule.span ℂ {f | ∃ i j k, i + j + k ≤ n ∧ f = wm i j k}

lemma Wn_mul {m n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Wn m) (hg : g ∈ Wn n) : f * g ∈ Wn (m + n) := by
  refine Submodule.span_induction (p := fun f _ => f * g ∈ Wn (m + n)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, j, k, h, rfl⟩
    refine Submodule.span_induction (p := fun g _ => wm i j k * g ∈ Wn (m + n)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i', j', k', h', rfl⟩
      refine Submodule.subset_span ⟨i + i', j + j', k + k', by omega, ?_⟩
      funext x; simp only [Pi.mul_apply, wm]; ring
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro p q _ _ hp hq; rw [mul_add]; exact Submodule.add_mem _ hp hq
    · intro r p _ hp; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro p q _ _ hp hq; rw [add_mul]; exact Submodule.add_mem _ hp hq
  · intro r p _ hp; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hp

lemma xc_Wn (i : Fin 3) : xc i ∈ Wn 1 := by
  have a : wm 1 0 0 ∈ Wn 1 := Submodule.subset_span ⟨1, 0, 0, by omega, rfl⟩
  have b : wm 0 1 0 ∈ Wn 1 := Submodule.subset_span ⟨0, 1, 0, by omega, rfl⟩
  have c : wm 0 0 1 ∈ Wn 1 := Submodule.subset_span ⟨0, 0, 1, by omega, rfl⟩
  have cj : ∀ x : E3, conj (ww x) = (x 0 : ℂ) - Complex.I * (x 1 : ℂ) := fun x => by
    simp only [ww, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  fin_cases i
  · have : xc 0 = (1 / 2 : ℂ) • (wm 1 0 0 + wm 0 1 0) := by
      funext x; simp only [Pi.smul_apply, Pi.add_apply, wm, pow_one, pow_zero, mul_one, one_mul, smul_eq_mul, cj, ww, xc]; ring
    exact this ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ a b)
  · have : xc 1 = (-(Complex.I) / 2) • (wm 1 0 0 - wm 0 1 0) := by
      funext x; simp only [Pi.smul_apply, Pi.sub_apply, wm, pow_one, pow_zero, mul_one, one_mul, smul_eq_mul, cj, ww, xc]
      linear_combination (x 1 : ℂ) * Complex.I_sq
    exact this ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ a b)
  · have : xc 2 = wm 0 0 1 := by funext x; simp only [wm, pow_one, pow_zero, one_mul]
    exact this ▸ c

lemma Wn_pow {f : E3 → ℂ} (h : f ∈ Wn 1) (n : ℕ) : f ^ n ∈ Wn n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span ⟨0, 0, 0, le_rfl, by funext x; simp [wm]⟩
  | succ n ih => rw [pow_succ]; exact Wn_mul ih h

theorem Vn_Sp {L : ℕ} {h : E3 → ℂ} (hh : h ∈ Vn L) : Sp L h := by
  refine Submodule.span_induction (p := fun h _ => Sp L h) ?_ (Sp.zero L) (fun f g _ _ hf hg => hf.add hg) (fun r f _ hf => hf.smul r) hh
  rintro _ ⟨a, b, c, k, rfl⟩
  have e : mon a b c = xc 0 ^ a * xc 1 ^ b * xc 2 ^ c := by funext x; simp [mon, xc]
  have m : mon a b c ∈ Wn (a + b + c) := e ▸ Wn_mul (Wn_mul (Wn_pow (xc_Wn 0) a) (Wn_pow (xc_Wn 1) b)) (Wn_pow (xc_Wn 2) c)
  refine Submodule.span_induction (p := fun h _ => Sp L h) ?_ (Sp.zero L) (fun f g _ _ hf hg => hf.add hg) (fun r f _ hf => hf.smul r) m
  rintro _ ⟨i, j, k', h', rfl⟩
  exact Sp_wm (by omega)

/-! ### orthonormality and eigenvalues -/

lemma ip_conj2 (f g : E3 → ℂ) : ip (fun x => conj (f x)) (fun x => conj (g x)) = conj (ip f g) := by
  rw [ip, ip, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_mul])

lemma Yp_cross {m n k l : ℕ} (h : m + n ≠ 0) : ip (fun x => conj (Yp m k x)) (Yp n l) = 0 := by
  have a : (fun x => conj (Yp m k x)) = ((1 / Real.sqrt (2 * Real.pi * Im m (Pd m k) (Pd m k)) : ℝ) : ℂ) • fun x => conj (yf m (Pd m k) x) := by
    funext x; simp only [Yp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [a, ← ip_conj, ip_smul_r, map_mul, ip_conj, Yp, ip_smul_r, ip_yf_conj h, mul_zero, mul_zero]

lemma Yp_diff {m n k l : ℕ} (h : m ≠ n) : ip (Yp m k) (Yp n l) = 0 := by
  rw [Yp, ← ip_conj, ip_smul_r, map_mul, ip_conj, Yp, ip_smul_r, ip_yf_ne h, mul_zero, mul_zero]

lemma Lam_conj {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) (x : E3) : Lam (fun x => conj (f x)) x = conj (Lam f x) := by
  unfold Lam
  rw [map_neg, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [La_conj p (vn_cont hf), La_conj p (vn_cont (La_mem p hf))]

lemma Lam_Yp {m l : ℕ} (h : m ≤ l) {x : E3} (hx : ‖x‖ = 1) : Lam (Yp m l) x = ((l * (l + 1) : ℕ) : ℂ) * Yp m l x := by
  rw [Yp, Lam_smul _ (yf_mem m (Pd m l)), Lam_Y m l hx]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma Yx_mem (L : ℕ) (j : Jx L) : Yx L j ∈ Vn j.1.1 := by
  rcases j with ⟨l, m | m⟩
  · exact Yp_mem (by have := m.2; omega)
  · exact conj_mem (Yp_mem (by have := m.2; omega))

theorem harm (L : ℕ) : Harm L (Yx L) (Lx L) where
  mem := fun j => vn_mono (by have := j.1.2; omega) (Yx_mem L j)
  on := fun i j => by
    rcases i with ⟨k, m | m⟩ <;> rcases j with ⟨l, n | n⟩
    · by_cases h : m.1 = n.1
      · have e : ip (Yx L ⟨k, Sum.inl m⟩) (Yx L ⟨l, Sum.inl n⟩) = if k.1 = l.1 then 1 else 0 := by
          change ip (Yp m.1 k.1) (Yp n.1 l.1) = _
          rw [← h]; exact Yp_ip (by have := m.2; omega) (by have := n.2; omega)
        rw [e]
        refine if_congr ⟨fun hk => ?_, fun hk => ?_⟩ rfl rfl
        · obtain rfl : k = l := Fin.ext hk
          obtain rfl : m = n := Fin.ext h
          rfl
        · exact congrArg (fun j : Jx L => j.1.1) hk
      · rw [if_neg]
        · exact Yp_diff h
        · intro hk
          obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hk
          exact h (congrArg Fin.val (Sum.inl.inj (eq_of_heq hk)))
    · rw [if_neg (by intro hk; obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hk; exact absurd (eq_of_heq hk) (by simp))]
      change ip (Yp m.1 k.1) (fun x => conj (Yp (n.1 + 1) l.1 x)) = 0
      rw [← ip_conj, Yp_cross (by omega), map_zero]
    · rw [if_neg (by intro hk; obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hk; exact absurd (eq_of_heq hk) (by simp))]
      exact Yp_cross (by omega)
    · by_cases h : m.1 = n.1
      · have e : ip (Yx L ⟨k, Sum.inr m⟩) (Yx L ⟨l, Sum.inr n⟩) = if k.1 = l.1 then 1 else 0 := by
          change ip (fun x => conj (Yp (m.1 + 1) k.1 x)) (fun x => conj (Yp (n.1 + 1) l.1 x)) = _
          rw [ip_conj2, ← h, Yp_ip (by have := m.2; omega) (by have := n.2; omega)]
          split_ifs <;> simp
        rw [e]
        refine if_congr ⟨fun hk => ?_, fun hk => ?_⟩ rfl rfl
        · obtain rfl : k = l := Fin.ext hk
          obtain rfl : m = n := Fin.ext h
          rfl
        · exact congrArg (fun j : Jx L => j.1.1) hk
      · rw [if_neg]
        · change ip (fun x => conj (Yp (m.1 + 1) k.1 x)) (fun x => conj (Yp (n.1 + 1) l.1 x)) = 0
          rw [ip_conj2, Yp_diff (by omega), map_zero]
        · intro hk
          obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hk
          exact h (congrArg Fin.val (Sum.inr.inj (eq_of_heq hk)))
  ev := fun j x hx => by
    rcases j with ⟨l, m | m⟩
    · change Lam (Yp m.1 l.1) x = _ * Yp m.1 l.1 x
      rw [Lam_Yp (by have := m.2; omega) hx, Lx]; push_cast; ring
    · change Lam (fun x => conj (Yp (m.1 + 1) l.1 x)) x = _ * conj (Yp (m.1 + 1) l.1 x)
      rw [Lam_conj (Yp_mem (by have := m.2; omega)), Lam_Yp (by have := m.2; omega) hx, map_mul, Complex.conj_natCast, Lx]; push_cast; ring
  sp := fun h hh => Vn_Sp hh

end HR

#print axioms HR.harm
