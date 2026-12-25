import Mathlib
open Matrix Finset
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace HR
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A real-linear map on matrices that is symmetric for the trace pairing and maps positive matrices to positive matrices. -/
structure PosMap (Φ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) : Prop where
  symm : ∀ A B : Matrix n n ℂ, A.IsHermitian → B.IsHermitian → ((A * Φ B).trace).re = ((B * Φ A).trace).re
  pos : ∀ A : Matrix n n ℂ, A.PosSemidef → (Φ A).PosSemidef

/-- the quadratic form `2 tr C δ² - tr δ Φ(δ)` as a bilinear form -/
noncomputable def qf (C : Matrix n n ℂ) (Φ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) (A B : Matrix n n ℂ) : ℝ :=
  ((C * (A * B + B * A)).trace).re - ((A * Φ B).trace).re

lemma psd_fac {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∃ X : Matrix n n ℂ, A = Xᴴ * X := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  exact ⟨X, hX⟩

lemma trace_fac (X B : Matrix n n ℂ) : (Xᴴ * X * B).trace = (X * B * Xᴴ).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  obtain ⟨X, rfl⟩ := psd_fac hA
  rw [trace_fac]
  exact (Complex.le_def.1 (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

/-- a positive definite matrix pairs strictly with a nonzero positive matrix -/
lemma trace_mul_pos {G A : Matrix n n ℂ} (hG : G.PosDef) (hA : A.PosSemidef) (h0 : A ≠ 0) : 0 < ((A * G).trace).re := by
  obtain ⟨X, rfl⟩ := psd_fac hA
  have hX : X ≠ 0 := fun h => h0 (by simp [h])
  rw [trace_fac, Matrix.trace, Complex.re_sum]
  have nn : ∀ i, 0 ≤ ((X * G * Xᴴ) i i).re := fun i =>
    (Complex.le_def.1 ((hG.posSemidef.mul_mul_conjTranspose_same X).diag_nonneg (i := i))).1
  refine Finset.sum_pos' (fun i _ => nn i) ?_
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra h; push_neg at h; exact hX (funext h)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have hv : star (X i) ≠ 0 := fun h => hi (by simpa using congrArg star h)
  have := hG.dotProduct_mulVec_pos hv
  have e2 : (X * G * Xᴴ) i i = star (star (X i)) ⬝ᵥ (G *ᵥ star (X i)) := by
    rw [star_star, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply]
  rw [e2]
  exact (Complex.lt_def.1 this).1

/-- positive and negative parts -/
lemma parts {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ A = P - N ∧ P * N = 0 ∧ N * P = 0 := by
  have h1 : IsSelfAdjoint A := hA
  refine ⟨A⁺, A⁻, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.1 (CFC.posPart_nonneg A)
  · exact Matrix.nonneg_iff_posSemidef.1 (CFC.negPart_nonneg A)
  · exact (CFC.posPart_sub_negPart A h1).symm
  · exact CFC.posPart_mul_negPart A
  · exact CFC.negPart_mul_posPart A

lemma sq_tr {A : Matrix n n ℂ} (hA : A.IsHermitian) : ((A * A).trace).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A j i = conj (A i j) := (hA.apply j i).symm
  rw [this, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

section
variable {C : Matrix n n ℂ} {Φ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ}

lemma qf_symm (hΦ : PosMap Φ) {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : qf C Φ A B = qf C Φ B A := by
  unfold qf; rw [hΦ.symm A B hA hB, add_comm (A * B)]
lemma qf_add_right (A B B' : Matrix n n ℂ) : qf C Φ A (B + B') = qf C Φ A B + qf C Φ A B' := by
  unfold qf; simp only [map_add, mul_add, add_mul, Matrix.trace_add, Complex.add_re]; ring
lemma qf_add_left (A A' B : Matrix n n ℂ) : qf C Φ (A + A') B = qf C Φ A B + qf C Φ A' B := by
  unfold qf; simp only [mul_add, add_mul, Matrix.trace_add, Complex.add_re]; ring
lemma qf_smul_right (t : ℝ) (A B : Matrix n n ℂ) : qf C Φ A (t • B) = t * qf C Φ A B := by
  unfold qf
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; ring
lemma qf_smul_left (t : ℝ) (A B : Matrix n n ℂ) : qf C Φ (t • A) B = t * qf C Φ A B := by
  unfold qf
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; ring

/-- replacing `A` by `|A|` does not increase the form -/
lemma qf_abs (hΦ : PosMap Φ) {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) (h1 : P * N = 0) (h2 : N * P = 0) :
    qf C Φ (P + N) (P + N) ≤ qf C Φ (P - N) (P - N) := by
  have a := trace_mul_nonneg hP (hΦ.pos N hN)
  have b := trace_mul_nonneg hN (hΦ.pos P hP)
  unfold qf
  have e1 : (P + N) * (P + N) = P * P + N * N := by rw [add_mul, mul_add, mul_add, h1, h2]; simp
  have e2 : (P - N) * (P - N) = P * P + N * N := by rw [sub_mul, mul_sub, mul_sub, h1, h2]; simp
  rw [e1, e2, map_add, map_sub]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  linarith

/-- **Non-commutative Perron–Frobenius (Barta) criterion.**  If `G` is positive definite and `C G + G C - Φ(G)` is positive,
then `2 tr C A² ≥ tr A Φ(A)` for every Hermitian `A`. -/
theorem pf (hC : C.IsHermitian) (hΦ : PosMap Φ) {G : Matrix n n ℂ} (hG : G.PosDef) (hL : (C * G + G * C - Φ G).PosSemidef)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ qf C Φ A A := by
  by_contra hneg
  push_neg at hneg
  let N : Matrix n n ℂ → ℝ := fun A => ((A * A).trace).re
  have hN0 : ∀ A : Matrix n n ℂ, A.IsHermitian → 0 ≤ N A := fun A h => by
    show 0 ≤ ((A * A).trace).re
    rw [sq_tr h]; positivity
  have hNz : ∀ A : Matrix n n ℂ, A.IsHermitian → N A = 0 → A = 0 := fun A h h0 => by
    have h0' : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 0 := by rw [← sq_tr h]; exact h0
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by positivity)).1 h0' i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 j (Finset.mem_univ _)
    simpa using h2
  let K : Set (Matrix n n ℂ) := {A | A.IsHermitian ∧ N A = 1}
  have cN : Continuous N := Complex.continuous_re.comp ((continuous_id.mul continuous_id).matrix_trace)
  have cΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have cq : Continuous fun A => qf C Φ A A := by
    unfold qf
    exact (Complex.continuous_re.comp ((continuous_const.mul ((continuous_id.mul continuous_id).add (continuous_id.mul continuous_id))).matrix_trace)).sub
      (Complex.continuous_re.comp ((continuous_id.mul cΦ).matrix_trace))
  have hK : IsCompact K := by
    have hb : IsCompact (Set.pi Set.univ fun _ : n => Set.pi Set.univ fun _ : n => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine IsCompact.of_isClosed_subset hb ?_ ?_
    · exact (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).inter (isClosed_eq cN continuous_const)
    · intro B hB i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 1 := by rw [← sq_tr hB.1]; exact hB.2
      have h2 : ‖B i j‖ ^ 2 ≤ 1 := by
        rw [← h1]
        exact (Finset.single_le_sum (f := fun j => ‖B i j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖B i j‖ ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
      nlinarith [norm_nonneg (B i j)]
  -- normalise `A`
  have hA0 : A ≠ 0 := fun h => by rw [h] at hneg; simp [qf] at hneg
  have hNA : 0 < N A := lt_of_le_of_ne (hN0 A hA) fun h => hA0 (hNz A hA h.symm)
  have hs : ∀ (t : ℝ) (B : Matrix n n ℂ), N (t • B) = t ^ 2 * N B := fun t B => by
    show (((t • B) * (t • B)).trace).re = t ^ 2 * ((B * B).trace).re
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; ring
  have hherm : ∀ (t : ℝ) (B : Matrix n n ℂ), B.IsHermitian → (t • B).IsHermitian := fun t B h => by
    show (t • B)ᴴ = t • B
    rw [Matrix.conjTranspose_smul, h.eq]; simp
  let A1 := (Real.sqrt (N A))⁻¹ • A
  have hA1 : A1 ∈ K := by
    refine ⟨hherm _ _ hA, ?_⟩
    show N ((Real.sqrt (N A))⁻¹ • A) = 1
    rw [hs, inv_pow, Real.sq_sqrt hNA.le, inv_mul_cancel₀ hNA.ne']
  obtain ⟨ρ0, hρ0, hmin⟩ := hK.exists_isMinOn ⟨A1, hA1⟩ cq.continuousOn
  have hlt : qf C Φ ρ0 ρ0 < 0 := by
    refine lt_of_le_of_lt (hmin hA1) ?_
    show qf C Φ ((Real.sqrt (N A))⁻¹ • A) ((Real.sqrt (N A))⁻¹ • A) < 0
    rw [qf_smul_left, qf_smul_right]
    have : 0 < (Real.sqrt (N A))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hNA)
    have := mul_pos this this
    nlinarith
  -- pass to the absolute value
  obtain ⟨P, M, hP, hM, e, h1, h2⟩ := parts hρ0.1
  set ρ := P + M with hρ
  have hρp : ρ.PosSemidef := hP.add hM
  have hρN : N ρ = 1 := by
    rw [← hρ0.2, e]
    show (((P + M) * (P + M)).trace).re = (((P - M) * (P - M)).trace).re
    congr 2
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, h1, h2]; simp
  have hle : qf C Φ ρ ρ ≤ qf C Φ ρ0 ρ0 := by rw [e]; exact qf_abs hΦ hP hM h1 h2
  set lam := qf C Φ ρ ρ with hlam
  have hl0 : lam < 0 := hle.trans_lt hlt
  have hall : ∀ B : Matrix n n ℂ, B.IsHermitian → lam * N B ≤ qf C Φ B B := by
    intro B hB
    rcases (hN0 B hB).eq_or_lt with h0 | h0
    · rw [hNz B hB h0.symm]; simp [qf, N]
    · have hb : (Real.sqrt (N B))⁻¹ • B ∈ K := by
        refine ⟨hherm _ _ hB, ?_⟩
        show N ((Real.sqrt (N B))⁻¹ • B) = 1
        rw [hs, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
      have h3 := hle.trans (hmin hb)
      simp only [qf_smul_left, qf_smul_right] at h3
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h0.le] at h3
      rw [mul_comm] at h3 ⊢
      calc N B * lam ≤ N B * ((N B)⁻¹ * qf C Φ B B) := by
            refine mul_le_mul_of_nonneg_left ?_ h0.le
            linarith [h3]
        _ = qf C Φ B B := by rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  -- first variation in the direction `G`
  have hGh : G.IsHermitian := hG.isHermitian
  have hbil : ∀ t : ℝ, 0 ≤ 2 * t * (qf C Φ ρ G - lam * ((ρ * G).trace).re) + t ^ 2 * (qf C Φ G G - lam * N G) := by
    intro t
    have h3 := hall (ρ + t • G) (hρp.isHermitian.add (hherm t G hGh))
    have e3 : N (ρ + t • G) = 1 + 2 * t * ((ρ * G).trace).re + t ^ 2 * N G := by
      rw [← hρN]
      show (((ρ + t • G) * (ρ + t • G)).trace).re = ((ρ * ρ).trace).re + 2 * t * ((ρ * G).trace).re + t ^ 2 * ((G * G).trace).re
      simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
      rw [Matrix.trace_mul_comm G ρ]; ring
    rw [e3] at h3
    simp only [qf_add_left, qf_add_right, qf_smul_left, qf_smul_right] at h3
    rw [qf_symm hΦ hGh hρp.isHermitian] at h3
    have : qf C Φ ρ ρ = lam := rfl
    rw [this] at h3
    nlinarith [h3]
  have hzero : qf C Φ ρ G - lam * ((ρ * G).trace).re = 0 := by
    set b := qf C Φ ρ G - lam * ((ρ * G).trace).re
    set c := qf C Φ G G - lam * N G
    by_contra hb
    have h4 := hbil (-b / (|c| + 1))
    have hc : 0 < |c| + 1 := by positivity
    have h5 : 2 * (-b / (|c| + 1)) * b + (-b / (|c| + 1)) ^ 2 * c = b ^ 2 / (|c| + 1) ^ 2 * (c - 2 * (|c| + 1)) := by
      field_simp; ring
    rw [h5] at h4
    have h6 : 0 < b ^ 2 / (|c| + 1) ^ 2 := by positivity
    have h7 : c - 2 * (|c| + 1) < 0 := by linarith [le_abs_self c, abs_nonneg c]
    nlinarith
  have hpos : 0 ≤ qf C Φ ρ G := by
    have h3 := trace_mul_nonneg hρp hL
    have e4 : ((ρ * (C * G + G * C - Φ G)).trace).re = qf C Φ ρ G := by
      unfold qf
      simp only [mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
      have a1 : (ρ * (C * G)).trace = (C * (G * ρ)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      have a2 : (ρ * (G * C)).trace = (C * (ρ * G)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [a1, a2]; ring
    rw [← e4]; exact h3
  have hstrict : 0 < ((ρ * G).trace).re := trace_mul_pos hG hρp fun h => by
    have : N ρ = 0 := by rw [h]; simp [N]
    rw [hρN] at this; exact one_ne_zero this
  nlinarith
end
end HR
#print axioms HR.pf
