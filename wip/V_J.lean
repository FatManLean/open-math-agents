import V_I
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### sums over harmonics as sums over sectors -/

/-- harmonic of degree `l` in the sector `s` -/
noncomputable def Ys (s : ℤ) (l : ℕ) : E3 → ℂ := if 0 ≤ s then Yp s.toNat l else fun x => conj (Yp (-s).toNat l x)

lemma Yx_Ys (L : ℕ) (j : Jx L) : Yx L j = Ys (sec L j) j.1.1 := by
  rcases j with ⟨l, m | m⟩
  · simp only [Yx, sec, Ys, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  · have h : ¬ (0 : ℤ) ≤ -((m.1 : ℤ) + 1) := by omega
    simp only [Yx, sec, Ys, if_neg h]
    have : (- -((m.1 : ℤ) + 1)).toNat = m.1 + 1 := by omega
    rw [this]

lemma icc_sum (F : ℤ → ℝ) (l : ℕ) : ∑ s ∈ Finset.Icc (-(l : ℤ)) l, F s = ∑ m ∈ Finset.range (l + 1), F m + ∑ m ∈ Finset.range l, F (-((m : ℤ) + 1)) := by
  induction l with
  | zero => simp
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert ((n + 1 : ℕ) : ℤ) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n]
    ring

/-- **sum over all harmonics of degree at most `L`** -/
theorem jx_sum (L : ℕ) (F : ℤ → ℕ → ℝ) : ∑ j : Jx L, F (sec L j) j.1.1 = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, F s l := by
  have h1 : ∑ j : Jx L, F (sec L j) j.1.1 = ∑ l ∈ Finset.range (L + 1), ∑ s ∈ Finset.Icc (-(l : ℤ)) l, F s l := by
    rw [Fintype.sum_sigma, Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_sum_type, icc_sum (fun s => F s l), Finset.sum_range, Finset.sum_range]
    rfl
  rw [h1]
  refine Finset.sum_comm' fun l s => ?_
  simp only [Finset.mem_range, Finset.mem_Icc]; omega

/-- double sums without coupling between sectors -/
theorem jx_sum2 (L : ℕ) (F : ℤ → ℕ → ℕ → ℝ) {G : Jx L → Jx L → ℝ} (h0 : ∀ i j, sec L i ≠ sec L j → G i j = 0)
    (h1 : ∀ i j, sec L i = sec L j → G i j = F (sec L i) i.1.1 j.1.1) :
    ∑ i, ∑ j, G i j = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, F s l k := by
  have mem : ∀ j : Jx L, sec L j ∈ Finset.Icc (-(L : ℤ)) L := fun j => by
    rcases j with ⟨l, m | m⟩ <;> have := l.2 <;> have := m.2 <;> simp only [sec, Finset.mem_Icc] <;> omega
  have e : ∀ i, ∑ j, G i j = ∑ k ∈ Finset.Icc (sec L i).natAbs L, F (sec L i) i.1.1 k := fun i => by
    have a : ∀ j, G i j = (fun (s : ℤ) (l : ℕ) => if s = sec L i then F (sec L i) i.1.1 l else 0) (sec L j) j.1.1 := fun j => by
      by_cases h : sec L i = sec L j
      · simp only [h, if_true]; rw [h1 i j h, h]
      · simp only [if_neg (Ne.symm h)]; exact h0 i j h
    simp only [a]
    rw [jx_sum L fun (s : ℤ) (l : ℕ) => if s = sec L i then F (sec L i) i.1.1 l else 0, Finset.sum_eq_single_of_mem _ (mem i)]
    · simp only [if_true]
    · intro s _ hs
      exact Finset.sum_eq_zero fun _ _ => if_neg hs
  simp only [e]
  exact jx_sum L fun s l => ∑ k ∈ Finset.Icc s.natAbs L, F s l k

/-- matrix element depending only on the size of the sector -/
noncomputable def ms (g : ℝ → ℝ) (m k l : ℕ) : ℝ :=
  1 / √(Im m (Pd m k) (Pd m k)) * (1 / √(Im m (Pd m l) (Pd m l))) * ∫ z in (-1 : ℝ)..1, ((1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l)).eval z * g z

lemma me_sec {L : ℕ} {g : ℝ → ℝ} (cg : Continuous g) {i j : Jx L} (h : sec L i = sec L j) : me L g i j = ((ms g (sec L i).natAbs i.1.1 j.1.1 : ℝ) : ℂ) := by
  unfold me
  rw [Yx_Ys, Yx_Ys, ← h]
  by_cases hs : 0 ≤ sec L i
  · have : (sec L i).toNat = (sec L i).natAbs := by omega
    simp only [Ys, if_pos hs]
    rw [me_Yp cg, this]; rfl
  · have : (-(sec L i)).toNat = (sec L i).natAbs := by omega
    simp only [Ys, if_neg hs]
    have e : (gz g * fun x => conj (Yp (-(sec L i)).toNat j.1.1 x)) = fun x => conj ((gz g * Yp (-(sec L i)).toNat j.1.1) x) := by
      funext x; simp only [Pi.mul_apply, map_mul, gz, Complex.conj_ofReal]
    rw [e, ip_conj2, me_Yp cg, Complex.conj_ofReal, this]; rfl

/-! ### the pointwise lower bound, sector by sector -/

/-- energy density of one sector at the radius `r`: `c` coefficients of the wave function, `x₁`, `x₂`, `A`, `B` those of the exchange fields; primes are derivatives -/
noncomputable def sq (L : ℕ) (r ka W R1 R2 q2 : ℝ) (g : ℝ → ℝ) (b : ℕ → ℕ → ℝ) (c c' x1 x1' x2 x2' A A' B B' : ℤ → ℕ → ℂ) (s : ℤ) : ℝ :=
  ∑ l ∈ Finset.Icc s.natAbs L, (ka / 2 * ‖c' s l‖ ^ 2 + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b s.natAbs l) * ‖c s l‖ ^ 2) -
    ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, (conj (c s l) * c s k).re * ms g s.natAbs l k +
  (∑ l ∈ Finset.Icc s.natAbs 1, (2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * ‖c s l‖ ^ 2 +
      (1 / (4 * Real.pi) * (‖x1' s l‖ ^ 2 + (l * (l + 1)) / r ^ 2 * ‖x1 s l‖ ^ 2) - 2 * R1 * (conj (c s l) * x1 s l).re) +
      (1 / (4 * Real.pi) * (‖x2' s l‖ ^ 2 + (l * (l + 1)) / r ^ 2 * ‖x2 s l‖ ^ 2) - 2 * R2 * (conj (c s l) * x2 s l).re) +
      (1 / (4 * Real.pi) * (3 * ‖A' s l‖ ^ 2 + ‖B' s l‖ ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * ‖B s l‖ ^ 2) -
        2 * q2 * (conj (c s l) * (A s l + B s l)).re))) -
  ∑ l ∈ Finset.Icc s.natAbs 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * ‖c s l‖ ^ 2 else 0)

/-- coefficients by sector and degree -/
noncomputable def co (f : E3 → ℂ) (s : ℤ) (l : ℕ) : ℂ := ip (Ys s l) f

/-- coefficients of the triple of fields, by sector and degree -/
noncomputable def als (s : ℤ) (l : ℕ) (ν : Fin 3) : ℂ := (1 / (4 * Real.pi) : ℂ) * ip (xc ν) (Ys s l)
noncomputable def coA (φ : Fin 3 → E3 → ℂ) (s : ℤ) (l : ℕ) : ℂ := ∑ ν, conj (als s l ν) * ip 1 (φ ν)
noncomputable def coB (φ : Fin 3 → E3 → ℂ) (s : ℤ) (l : ℕ) : ℂ := ∑ ν, ip (xc ν * Ys s l - als s l ν • 1) (φ ν)

lemma cA_eq (φ : Fin 3 → E3 → ℂ) (j : Jx 1) : cA φ j = coA φ (sec 1 j) j.1.1 := by unfold cA coA al als; rw [Yx_Ys]
lemma cB_eq (φ : Fin 3 → E3 → ℂ) (j : Jx 1) : cB φ j = coB φ (sec 1 j) j.1.1 := by unfold cB coB VB al als; rw [Yx_Ys]
lemma ip_co {L : ℕ} (f : E3 → ℂ) (j : Jx L) : ip (Yx L j) f = co f (sec L j) j.1.1 := by rw [Yx_Ys]; rfl

lemma restrict {L n : ℕ} (hn : n ≤ L) (F : ℤ → ℕ → ℝ) : ∑ s ∈ Finset.Icc (-(n : ℤ)) n, ∑ l ∈ Finset.Icc s.natAbs n, F s l =
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs n, F s l := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun s _ hs => ?_
  rw [Finset.Icc_eq_empty (by simp only [Finset.mem_Icc] at hs; omega), Finset.sum_empty]

/-- **pointwise lower bound of the energy density** -/
theorem dens_low {L : ℕ} (hL : 2 ≤ L) {r : ℝ} (hr : 0 < r) {f f' φ1 φ1' φ2 φ2' : E3 → ℂ} {φ φ' : Fin 3 → E3 → ℂ}
    (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) (cf' : Continuous f') (c1 : ContDiff ℝ 1 φ1) (c1' : Continuous φ1') (c2 : ContDiff ℝ 1 φ2) (c2' : Continuous φ2')
    (cφ : ∀ ν, ContDiff ℝ 1 (φ ν)) (cφ' : ∀ ν, Continuous (φ' ν)) {ka W R1 R2 q2 : ℝ} (hk : 0 ≤ ka) {g : ℝ → ℝ} (cg : Continuous g) {α β G : ℝ}
    (hα : α ≤ ka / 2 / r ^ 2) (tail : ∀ h : E3 → ℂ, ContDiff ℝ 1 h → HasCompactSupport h → nw g h ≤ α * ad h + β * nq h)
    (hG : 0 < G) (hG' : G ≤ (ka / 2 / r ^ 2 - α) * ((L + 1) * (L + 2)) + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - β)
    {b : ℕ → ℕ → ℝ} (hb : ∀ m l, 0 < b m l) {E : ℕ → ℝ} (hE : ∀ l ≤ L, ∃ q : Polynomial ℝ, q.natDegree + l ≤ L ∧
      (2 * l + 1) / 2 * ∫ z in (-1 : ℝ)..1, (g z - q.eval z) ^ 2 ≤ E l)
    (hs : ∀ m ≤ L, ∑ l ∈ Finset.Icc m L, E l / b m l ≤ G) :
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, sq L r ka W R1 R2 q2 g b (co f) (co f') (co φ1) (co φ1') (co φ2) (co φ2') (coA φ) (coA φ') (coB φ) (coB φ') s ≤
      ka / 2 * (nq f' + ad f / r ^ 2) + W * nq f - nw g f + (1 / (4 * Real.pi) * (nq φ1' + ad φ1 / r ^ 2) - 2 * R1 * (ip f φ1).re) +
      (1 / (4 * Real.pi) * (nq φ2' + ad φ2 / r ^ 2) - 2 * R2 * (ip f φ2).re) +
      (1 / (4 * Real.pi) * (∑ ν, nq (φ' ν) + (∑ ν, ad (φ ν)) / r ^ 2) - 2 * q2 * (∑ ν, ip (xc ν * f) (φ ν)).re) := by
  have pp := Real.pi_pos
  have r2 : 0 < r ^ 2 := by positivity
  set Y := 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) with hY
  have Bp : 0 < 1 / (4 * Real.pi) / r ^ 2 := by positivity
  -- the five inequalities
  have i1 := bessel_sph (harm L) cf'
  have i2 := sph_pot (L := L) cf sf cg (A := ka / 2 / r ^ 2) (W := W - Y) hα tail hG hG' (b := fun j => b (sec L j).natAbs j.1.1) (fun j => hb _ _)
    (E := fun j => E j.1.1) (fun j => hE _ (by have := j.1.2; omega)) (fun s => by
      by_cases hsL : s.natAbs ≤ L
      · refine le_trans (le_of_eq ?_) (hs s.natAbs hsL)
        have e := jx_sum L fun (t : ℤ) (l : ℕ) => if t = s then E l / b t.natAbs l else 0
        rw [Finset.sum_filter, e, Finset.sum_eq_single_of_mem s (by simp only [Finset.mem_Icc]; omega) fun t _ ht => Finset.sum_eq_zero fun _ _ => if_neg ht]
        simp only [if_true]
      · refine le_trans (le_of_eq ?_) hG.le
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        have h1 := (Finset.mem_filter.1 hj).2
        rcases j with ⟨l, m | m⟩ <;> have := l.2 <;> have := m.2 <;> simp only [sec] at h1 <;> omega)
  have i3 := ex_s cf c1 (B := 1 / (4 * Real.pi) / r ^ 2) (κ := 2 * R1) Bp
  have i4 := ex_s cf c2 (B := 1 / (4 * Real.pi) / r ^ 2) (κ := 2 * R2) Bp
  have i5 := ex_p cf cφ (B := 1 / (4 * Real.pi) / r ^ 2) (κ := 2 * q2) Bp
  have i6 := bessel_sph (harm 1) c1'
  have i7 := bessel_sph (harm 1) c2'
  have i8 := bessel_p cφ'
  have k1 : ∀ x : ℝ, (2 * x) ^ 2 / (24 * (1 / (4 * Real.pi) / r ^ 2)) = 2 * Real.pi / 3 * r ^ 2 * x ^ 2 := fun x => by field_simp; ring
  have k2 : (2 * q2) ^ 2 / (4 * (1 / (4 * Real.pi) / r ^ 2)) = 4 * Real.pi * r ^ 2 * q2 ^ 2 := by field_simp; ring
  rw [k1] at i3 i4
  rw [k2] at i5
  -- rewrite everything by sectors
  simp only [ip_co, cA_eq, cB_eq] at i1 i2 i3 i4 i5 i6 i7 i8
  have hc2 : ∑ j ∈ univ.filter (fun j : Jx 2 => j.1.1 = 2), ‖co f (sec 2 j) j.1.1‖ ^ 2 = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 2, if l = 2 then ‖co f s l‖ ^ 2 else 0 := by
    rw [Finset.sum_filter, ← restrict hL]
    exact jx_sum 2 fun (s : ℤ) (l : ℕ) => if l = 2 then ‖co f s l‖ ^ 2 else 0
  have hL1 : 1 ≤ L := by omega
  have J1 : ∀ F : ℤ → ℕ → ℝ, ∑ j : Jx 1, F (sec 1 j) j.1.1 = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, F s l := fun F => by
    rw [jx_sum 1 F]; exact restrict hL1 F
  have m1 : (∑ i : Jx L, ∑ j : Jx L, conj (co f (sec L i) i.1.1) * co f (sec L j) j.1.1 * me L g i j).re =
      ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, (conj (co f s l) * co f s k).re * ms g s.natAbs l k := by
    rw [Complex.re_sum]
    simp only [Complex.re_sum]
    refine jx_sum2 L (fun s l k => (conj (co f s l) * co f s k).re * ms g s.natAbs l k) (fun i j h => ?_) fun i j h => ?_
    · have : me L g i j = 0 := sec_orth h cg
      rw [this, mul_zero, Complex.zero_re]
    · rw [me_sec cg h, ← h, mul_comm, Complex.re_ofReal_mul, mul_comm]
  rw [m1] at i2
  rw [hc2] at i5
  have e1 := jx_sum L fun s l => ‖co f' s l‖ ^ 2
  have e2 := jx_sum L fun s l => (ka / 2 / r ^ 2 * (l * (l + 1)) + (W - Y) - b s.natAbs l) * ‖co f s l‖ ^ 2
  have e3 := J1 fun s l => ‖co f s l‖ ^ 2
  have i2' := i2
  simp only [Lx] at i2' i3 i4
  rw [e2] at i2'
  rw [e1] at i1
  -- the exchange sums
  have a3 := J1 fun s l => 1 / (4 * Real.pi) / r ^ 2 * (l * (l + 1)) * ‖co φ1 s l‖ ^ 2 - 2 * R1 * (conj (co f s l) * co φ1 s l).re
  have a4 := J1 fun s l => 1 / (4 * Real.pi) / r ^ 2 * (l * (l + 1)) * ‖co φ2 s l‖ ^ 2 - 2 * R2 * (conj (co f s l) * co φ2 s l).re
  have a5 := J1 fun s l => 1 / (4 * Real.pi) / r ^ 2 * ((if l = 0 then 2 else 6) / (if l = 0 then 1 else 2 / 3)) * ‖coB φ s l‖ ^ 2 -
    2 * q2 * (conj (co f s l) * (coA φ s l + coB φ s l)).re
  have a6 := J1 fun s l => ‖co φ1' s l‖ ^ 2
  have a7 := J1 fun s l => ‖co φ2' s l‖ ^ 2
  have a8 := J1 fun s l => 3 * ‖coA φ' s l‖ ^ 2 + ‖coB φ' s l‖ ^ 2 / (if l = 0 then 1 else 2 / 3)
  simp only [lb, nb] at i5 i8
  rw [a3, e3] at i3
  rw [a4, e3] at i4
  rw [a5, e3] at i5
  rw [a6] at i6
  rw [a7] at i7
  rw [a8] at i8
  -- the sum of the sector densities
  have tot : ∑ s ∈ Finset.Icc (-(L : ℤ)) L, sq L r ka W R1 R2 q2 g b (co f) (co f') (co φ1) (co φ1') (co φ2) (co φ2') (coA φ) (coA φ') (coB φ) (coB φ') s =
      ka / 2 * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, ‖co f' s l‖ ^ 2) +
      (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, (ka / 2 / r ^ 2 * (l * (l + 1)) + (W - Y) - b s.natAbs l) * ‖co f s l‖ ^ 2) -
      (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, (conj (co f s l) * co f s k).re * ms g s.natAbs l k) +
      Y * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, ‖co f s l‖ ^ 2) +
      (1 / (4 * Real.pi) * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, ‖co φ1' s l‖ ^ 2) +
        ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, (1 / (4 * Real.pi) / r ^ 2 * (l * (l + 1)) * ‖co φ1 s l‖ ^ 2 - 2 * R1 * (conj (co f s l) * co φ1 s l).re)) +
      (1 / (4 * Real.pi) * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, ‖co φ2' s l‖ ^ 2) +
        ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, (1 / (4 * Real.pi) / r ^ 2 * (l * (l + 1)) * ‖co φ2 s l‖ ^ 2 - 2 * R2 * (conj (co f s l) * co φ2 s l).re)) +
      (1 / (4 * Real.pi) * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, (3 * ‖coA φ' s l‖ ^ 2 + ‖coB φ' s l‖ ^ 2 / (if l = 0 then 1 else 2 / 3))) +
        ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 1, (1 / (4 * Real.pi) / r ^ 2 * ((if l = 0 then 2 else 6) / (if l = 0 then 1 else 2 / 3)) * ‖coB φ s l‖ ^ 2 -
          2 * q2 * (conj (co f s l) * (coA φ s l + coB φ s l)).re)) -
      8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * (∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs 2, if l = 2 then ‖co f s l‖ ^ 2 else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold sq
    rw [← hY]
    have r0 := r2.ne'
    congr 1
    · congr 1
      · congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      · simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = 0
        · simp only [hl, if_true]; push_cast; ring
        · simp only [if_neg hl]; ring
    · exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [tot]
  have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ ka / 2)
  have q4 : 0 ≤ 1 / (4 * Real.pi) := by positivity
  have j6 := mul_le_mul_of_nonneg_left i6 q4
  have j7 := mul_le_mul_of_nonneg_left i7 q4
  have j8 := mul_le_mul_of_nonneg_left i8 q4
  have z1 : ka / 2 * (nq f' + ad f / r ^ 2) = ka / 2 * nq f' + ka / 2 / r ^ 2 * ad f := by ring
  have z2 : ∀ x y : ℝ, 1 / (4 * Real.pi) * (x + y / r ^ 2) = 1 / (4 * Real.pi) * x + 1 / (4 * Real.pi) / r ^ 2 * y := fun x y => by ring
  rw [z1, z2, z2, z2]
  have yy : Y = 2 * Real.pi / 3 * r ^ 2 * R1 ^ 2 + 2 * Real.pi / 3 * r ^ 2 * R2 ^ 2 + 4 * Real.pi * r ^ 2 * q2 ^ 2 * (1 / 6) := by rw [hY]; ring
  nlinarith [i2', i3, i4, i5, j1, j6, j7, j8]

end HR

#print axioms HR.dens_low
