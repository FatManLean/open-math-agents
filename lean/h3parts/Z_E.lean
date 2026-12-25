import Z_C
import Z_D
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

lemma co_deriv (i : Fin 3) (x : E3) :
    HasFDerivAt (fun x : E3 => ((x i : ℝ) : ℂ)) (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
  (Complex.ofRealCLM.hasFDerivAt).comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma pd_mon (a b c : ℕ) (x : E3) :
    pd (mon a b c) 0 x = a * mon (a - 1) b c x ∧ pd (mon a b c) 1 x = b * mon a (b - 1) c x ∧ pd (mon a b c) 2 x = c * mon a b (c - 1) x := by
  have h := (((co_deriv 0 x).pow a).mul ((co_deriv 1 x).pow b)).mul ((co_deriv 2 x).pow c)
  have h' : fderiv ℝ (mon a b c) x = _ := h.fderiv
  unfold pd
  rw [h']
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [e, mon]
    try ring

/-- generator of rotations in the plane `(i, j)` -/
noncomputable def Lo (i j : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ := (x i : ℂ) * pd f j x - (x j : ℂ) * pd f i x

noncomputable def La (p : Fin 3) (f : E3 → ℂ) : E3 → ℂ := Lo (![0, 0, 1] p) (![1, 2, 2] p) f

lemma La_mon (a b c : ℕ) :
    La 0 (mon a b c) = (b : ℂ) • mon (a + 1) (b - 1) c - (a : ℂ) • mon (a - 1) (b + 1) c ∧
    La 1 (mon a b c) = (c : ℂ) • mon (a + 1) b (c - 1) - (a : ℂ) • mon (a - 1) b (c + 1) ∧
    La 2 (mon a b c) = (c : ℂ) • mon a (b + 1) (c - 1) - (b : ℂ) • mon a (b - 1) (c + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext x
    obtain ⟨h0, h1, h2⟩ := pd_mon a b c x
    simp only [La, Lo, Matrix.cons_val, h0, h1, h2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mon]
    ring

lemma pd_add {f g : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : Fin 3) (x : E3) : pd (f + g) α x = pd f α x + pd g α x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.add (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  unfold pd; rw [h]; rfl

lemma pd_smul (r : ℂ) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (α : Fin 3) (x : E3) : pd (r • f) α x = r * pd f α x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.const_smul r).fderiv
  unfold pd; rw [h]; rfl

lemma pd_mul {f g : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : Fin 3) (x : E3) :
    pd (f * g) α x = f x * pd g α x + g x * pd f α x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  unfold pd; rw [h]; rfl

lemma pd_conj {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (α : Fin 3) (x : E3) : pd (fun y => conj (f y)) α x = conj (pd f α x) := by
  have h := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => conj (f y)) x = _ := h
  unfold pd; rw [h']; rfl

lemma La_add (p : Fin 3) {f g : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : La p (f + g) = La p f + La p g := by
  funext x; simp only [La, Lo, Pi.add_apply, pd_add hf hg]; ring

lemma La_smul (p : Fin 3) (r : ℂ) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) : La p (r • f) = r • La p f := by
  funext x; simp only [La, Lo, Pi.smul_apply, smul_eq_mul, pd_smul r hf]; ring

lemma La_mul (p : Fin 3) {f g : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : La p (f * g) = La p f * g + f * La p g := by
  funext x; simp only [La, Lo, Pi.add_apply, Pi.mul_apply, pd_mul hf hg]; ring

lemma La_conj (p : Fin 3) {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) : La p (fun y => conj (f y)) = fun x => conj (La p f x) := by
  funext x; simp only [La, Lo, pd_conj hf, map_sub, map_mul, Complex.conj_ofReal]

lemma zmon (k : ℕ) {a b c n : ℕ} (h : k ≠ 0 → a + b + c ≤ n) : (k : ℂ) • mon a b c ∈ Vn n := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · exact Submodule.smul_mem _ _ (mon_mem (h hk.ne'))

lemma La_mem (p : Fin 3) {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : La p f ∈ Vn n := by
  refine Submodule.span_induction (p := fun f _ => La p f ∈ Vn n) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, h, rfl⟩
    obtain ⟨h0, h1, h2⟩ := La_mon a b c
    fin_cases p
    · exact h0 ▸ Submodule.sub_mem _ (zmon b (by omega)) (zmon a (by omega))
    · exact h1 ▸ Submodule.sub_mem _ (zmon c (by omega)) (zmon a (by omega))
    · exact h2 ▸ Submodule.sub_mem _ (zmon c (by omega)) (zmon b (by omega))
  · have : La p (0 : E3 → ℂ) = 0 := by
      have := La_smul p 0 (f := (0 : E3 → ℂ)) contDiff_const
      simpa using this
    rw [this]; exact Submodule.zero_mem _
  · intro f g hf hg h1 h2
    rw [La_add p (vn_cont hf) (vn_cont hg)]; exact Submodule.add_mem _ h1 h2
  · intro r f hf h
    rw [La_smul p r (vn_cont hf)]; exact Submodule.smul_mem _ _ h

lemma mon_conj (a b c : ℕ) (x : E3) : conj (mon a b c x) = mon a b c x := by
  simp only [mon, map_mul, map_pow, Complex.conj_ofReal]

lemma conj_mem {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : (fun x => conj (f x)) ∈ Vn n := by
  refine Submodule.span_induction (p := fun f _ => (fun x => conj (f x)) ∈ Vn n) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, h, rfl⟩
    simp only [mon_conj]
    exact mon_mem h
  · have : (fun x : E3 => conj ((0 : E3 → ℂ) x)) = 0 := by funext x; simp
    rw [this]; exact Submodule.zero_mem _
  · intro f g _ _ h1 h2
    have := Submodule.add_mem _ h1 h2
    refine (congrArg (· ∈ Vn n) (funext fun x => ?_)).mpr this
    simp
  · intro r f _ h
    have := Submodule.smul_mem _ (conj r) h
    refine (congrArg (· ∈ Vn n) (funext fun x => ?_)).mpr this
    simp

lemma mon_int (a b c : ℕ) : ∫ ω, mon a b c ω.1 ∂sg = (sI a b c : ℂ) := by
  have e1 : ∀ x : E3, mon a b c x = ((rmon a b c x : ℝ) : ℂ) := fun x => by simp only [mon, rmon]; push_cast; ring
  simp only [e1]
  exact integral_ofReal (𝕜 := ℂ)

lemma vn_int {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : Integrable (fun ω : sphere (0 : E3) 1 => f ω.1) sg := sg_int (vn_cont hf).continuous

lemma lin2 (r s : ℂ) {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) :
    ∫ ω, (r • f - s • g) ω.1 ∂sg = r * ∫ ω, f ω.1 ∂sg - s * ∫ ω, g ω.1 ∂sg := by
  have := integral_sub ((sg_int cf).const_mul r) ((sg_int cg).const_mul s)
  rw [integral_const_mul, integral_const_mul] at this
  exact this

/-- integrals of rotational derivatives vanish -/
lemma rot (p : Fin 3) {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : ∫ ω, La p f ω.1 ∂sg = 0 := by
  have cm : ∀ a b c, Continuous (mon a b c) := fun a b c => (vn_cont (mon_mem (le_refl (a + b + c)))).continuous
  refine Submodule.span_induction (p := fun f _ => ∫ ω, La p f ω.1 ∂sg = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, h, rfl⟩
    obtain ⟨h0, h1, h2⟩ := La_mon a b c
    fin_cases p
    · show ∫ ω, La 0 (mon a b c) ω.1 ∂sg = 0
      rw [h0, lin2 _ _ (cm _ _ _) (cm _ _ _), mon_int, mon_int]
      have := sI_rot a b c
      exact_mod_cast sub_eq_zero.2 this
    · show ∫ ω, La 1 (mon a b c) ω.1 ∂sg = 0
      rw [h1, lin2 _ _ (cm _ _ _) (cm _ _ _), mon_int, mon_int, (sI_swap (a + 1) b (c - 1)).2, (sI_swap (a - 1) b (c + 1)).2]
      have := sI_rot a c b
      exact_mod_cast sub_eq_zero.2 this
    · show ∫ ω, La 2 (mon a b c) ω.1 ∂sg = 0
      rw [h2, lin2 _ _ (cm _ _ _) (cm _ _ _), mon_int, mon_int, (sI_swap a (b + 1) (c - 1)).1, (sI_swap a (b - 1) (c + 1)).1,
        (sI_swap (b + 1) a (c - 1)).2, (sI_swap (b - 1) a (c + 1)).2]
      have := sI_rot b c a
      exact_mod_cast sub_eq_zero.2 this
  · have : La p (0 : E3 → ℂ) = 0 := by
      have := La_smul p 0 (f := (0 : E3 → ℂ)) contDiff_const
      simpa using this
    simp [this]
  · intro f g hf hg h1 h2
    rw [La_add p (vn_cont hf) (vn_cont hg)]
    have := integral_add (vn_int (La_mem p hf)) (vn_int (La_mem p hg))
    exact this.trans (by rw [h1, h2, add_zero])
  · intro r f hf h
    rw [La_smul p r (vn_cont hf)]
    have := integral_const_mul (μ := sg) r (fun ω : sphere (0 : E3) 1 => La p f ω.1)
    exact this.trans (by rw [h, mul_zero])

/-- the angular Laplacian -/
noncomputable def Lam (f : E3 → ℂ) (x : E3) : ℂ := -∑ p, La p (La p f) x

lemma Lam_mem {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn n) : Lam f ∈ Vn n := by
  have : Lam f = -∑ p, La p (La p f) := by funext x; simp [Lam]
  rw [this]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun p _ => La_mem p (La_mem p hf))

lemma Lam_add {n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Vn n) (hg : g ∈ Vn n) (x : E3) : Lam (f + g) x = Lam f x + Lam g x := by
  unfold Lam
  rw [← neg_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [La_add p (vn_cont hf) (vn_cont hg), La_add p (vn_cont (La_mem p hf)) (vn_cont (La_mem p hg))]; rfl

lemma Lam_smul {n : ℕ} (r : ℂ) {f : E3 → ℂ} (hf : f ∈ Vn n) (x : E3) : Lam (r • f) x = r * Lam f x := by
  unfold Lam
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [La_smul p r (vn_cont hf), La_smul p r (vn_cont (La_mem p hf))]; rfl

/-- integration by parts on the sphere -/
lemma byparts {m n : ℕ} {f g : E3 → ℂ} (hf : f ∈ Vn m) (hg : g ∈ Vn n) :
    ∫ ω, ∑ p, conj (La p f ω.1) * La p g ω.1 ∂sg = ∫ ω, conj (f ω.1) * Lam g ω.1 ∂sg := by
  have ii : ∀ {f g : E3 → ℂ} {m n : ℕ}, f ∈ Vn m → g ∈ Vn n → Integrable (fun ω : sphere (0 : E3) 1 => conj (f ω.1) * g ω.1) sg :=
    fun hf hg => vn_int (vn_mul (conj_mem hf) hg)
  have key : ∀ p, ∫ ω, conj (La p f ω.1) * La p g ω.1 ∂sg = -∫ ω, conj (f ω.1) * La p (La p g) ω.1 ∂sg := by
    intro p
    have h := rot p (vn_mul (conj_mem hf) (La_mem p hg))
    rw [La_mul p (vn_cont (conj_mem hf)) (vn_cont (La_mem p hg)), La_conj p (vn_cont hf)] at h
    have h2 := integral_add (ii (La_mem p hf) (La_mem p hg)) (ii hf (La_mem p (La_mem p hg)))
    exact eq_neg_of_add_eq_zero_left (h2.symm.trans h)
  rw [integral_finsetSum _ fun p _ => ii (La_mem p hf) (La_mem p hg)]
  simp only [key]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun p _ => ii hf (La_mem p (La_mem p hg)), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Lam]
  rw [mul_neg, Finset.mul_sum]

lemma La_sq (a b c : ℕ) (x : E3) :
    La 0 (La 0 (mon a b c)) x = (b * (b - 1) * ((x 0 : ℂ) ^ (a + 2) * (x 1 : ℂ) ^ (b - 2)) + a * (a - 1) * ((x 0 : ℂ) ^ (a - 2) * (x 1 : ℂ) ^ (b + 2)) -
        (2 * a * b + a + b) * ((x 0 : ℂ) ^ a * (x 1 : ℂ) ^ b)) * (x 2 : ℂ) ^ c ∧
    La 1 (La 1 (mon a b c)) x = (c * (c - 1) * ((x 0 : ℂ) ^ (a + 2) * (x 2 : ℂ) ^ (c - 2)) + a * (a - 1) * ((x 0 : ℂ) ^ (a - 2) * (x 2 : ℂ) ^ (c + 2)) -
        (2 * a * c + a + c) * ((x 0 : ℂ) ^ a * (x 2 : ℂ) ^ c)) * (x 1 : ℂ) ^ b ∧
    La 2 (La 2 (mon a b c)) x = (c * (c - 1) * ((x 1 : ℂ) ^ (b + 2) * (x 2 : ℂ) ^ (c - 2)) + b * (b - 1) * ((x 1 : ℂ) ^ (b - 2) * (x 2 : ℂ) ^ (c + 2)) -
        (2 * b * c + b + c) * ((x 1 : ℂ) ^ b * (x 2 : ℂ) ^ c)) * (x 0 : ℂ) ^ a := by
  have cm : ∀ a b c, ContDiff ℝ 1 (mon a b c) := fun a b c => vn_cont (mon_mem (le_refl (a + b + c)))
  have ls : ∀ (p : Fin 3) (r s : ℂ) (f g : E3 → ℂ), ContDiff ℝ 1 f → ContDiff ℝ 1 g → La p (r • f - s • g) = r • La p f - s • La p g := by
    intro p r s f g hf hg
    have e1 : r • f - s • g = r • f + (-s) • g := by rw [neg_smul, sub_eq_add_neg]
    have hf' : ContDiff ℝ 1 (r • f) := contDiff_const.smul hf
    have hg' : ContDiff ℝ 1 ((-s) • g) := contDiff_const.smul hg
    rw [e1, La_add p hf' hg', La_smul p r hf, La_smul p (-s) hg, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [(La_mon a b c).1, ls 0 _ _ _ _ (cm _ _ _) (cm _ _ _), (La_mon _ _ c).1, (La_mon _ _ c).1]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mon]
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp <;> ring
  · rw [(La_mon a b c).2.1, ls 1 _ _ _ _ (cm _ _ _) (cm _ _ _), (La_mon _ b _).2.1, (La_mon _ b _).2.1]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mon]
    rcases a with _ | _ | a <;> rcases c with _ | _ | c <;> simp <;> ring
  · rw [(La_mon a b c).2.2, ls 2 _ _ _ _ (cm _ _ _) (cm _ _ _), (La_mon a _ _).2.2, (La_mon a _ _).2.2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mon]
    rcases b with _ | _ | b <;> rcases c with _ | _ | c <;> simp <;> ring

lemma Lam_mon (a b c : ℕ) {x : E3} (hx : ‖x‖ = 1) :
    Lam (mon a b c) x = ((a + b + c : ℕ) : ℂ) * ((a + b + c : ℕ) + 1) * mon a b c x -
      (((a * (a - 1) : ℕ) : ℂ) * mon (a - 2) b c x + ((b * (b - 1) : ℕ) : ℂ) * mon a (b - 2) c x + ((c * (c - 1) : ℕ) : ℂ) * mon a b (c - 2) x) := by
  obtain ⟨h0, h1, h2⟩ := La_sq a b c x
  have n1 : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact_mod_cast this
  have cs : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℂ) = (k : ℂ) * (k - 1) := fun k => by
    rcases k with _ | k <;> simp
  have pw : ∀ (k : ℕ) (z : ℂ), (k : ℂ) * (k - 1) * (z ^ 2 * z ^ (k - 2)) = k * (k - 1) * z ^ k := fun k z => by
    rcases k with _ | _ | k
    · simp
    · simp
    · have e2 : k + 1 + 1 - 2 = k := by omega
      rw [e2]; push_cast; ring
  have pa := pw a (x 0)
  have pb := pw b (x 1)
  have pc := pw c (x 2)
  unfold Lam
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [cs, mon]
  push_cast
  linear_combination ((x 1 : ℂ) ^ b * (x 2 : ℂ) ^ c) * pa + ((x 0 : ℂ) ^ a * (x 2 : ℂ) ^ c) * pb + ((x 0 : ℂ) ^ a * (x 1 : ℂ) ^ b) * pc -
    ((a : ℂ) * (a - 1) * (x 0 : ℂ) ^ (a - 2) * (x 1 : ℂ) ^ b * (x 2 : ℂ) ^ c + (b : ℂ) * (b - 1) * (x 0 : ℂ) ^ a * (x 1 : ℂ) ^ (b - 2) * (x 2 : ℂ) ^ c +
      (c : ℂ) * (c - 1) * (x 0 : ℂ) ^ a * (x 1 : ℂ) ^ b * (x 2 : ℂ) ^ (c - 2)) * n1

/-- on polynomials of degree `n + 1` the angular Laplacian is `(n + 1) (n + 2)` up to lower degree -/
lemma Lam_top {n : ℕ} {f : E3 → ℂ} (hf : f ∈ Vn (n + 1)) :
    ∃ f' ∈ Vn n, ∀ x : E3, ‖x‖ = 1 → Lam f x = ((n : ℂ) + 1) * (n + 2) * f x + f' x := by
  refine Submodule.span_induction (p := fun f _ => ∃ f' ∈ Vn n, ∀ x : E3, ‖x‖ = 1 → Lam f x = ((n : ℂ) + 1) * (n + 2) * f x + f' x) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, h, rfl⟩
    refine ⟨(((a + b + c : ℕ) : ℂ) * ((a + b + c : ℕ) + 1) - ((n : ℂ) + 1) * (n + 2)) • mon a b c -
      (((a * (a - 1) : ℕ) : ℂ) • mon (a - 2) b c + ((b * (b - 1) : ℕ) : ℂ) • mon a (b - 2) c + ((c * (c - 1) : ℕ) : ℂ) • mon a b (c - 2)), ?_, ?_⟩
    · refine Submodule.sub_mem _ ?_ (Submodule.add_mem _ (Submodule.add_mem _ (zmon _ ?_) (zmon _ ?_)) (zmon _ ?_))
      · rcases Nat.lt_or_ge (a + b + c) (n + 1) with h1 | h1
        · exact Submodule.smul_mem _ _ (mon_mem (by omega))
        · have : a + b + c = n + 1 := le_antisymm h h1
          rw [this]
          have e0 : (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) + 1) - ((n : ℂ) + 1) * (n + 2)) = 0 := by push_cast; ring
          rw [e0, zero_smul]; exact Submodule.zero_mem _
      · intro hk
        have : 2 ≤ a := by
          by_contra h2
          interval_cases a <;> simp at hk
        omega
      · intro hk
        have : 2 ≤ b := by
          by_contra h2
          interval_cases b <;> simp at hk
        omega
      · intro hk
        have : 2 ≤ c := by
          by_contra h2
          interval_cases c <;> simp at hk
        omega
    · intro x hx
      rw [Lam_mon a b c hx]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · refine ⟨0, Submodule.zero_mem _, fun x _ => ?_⟩
    have := Lam_smul 0 (Submodule.zero_mem (Vn n)) x
    simpa using this
  · rintro f g hf hg ⟨f', h1, h2⟩ ⟨g', h3, h4⟩
    refine ⟨f' + g', Submodule.add_mem _ h1 h3, fun x hx => ?_⟩
    rw [Lam_add hf hg, h2 x hx, h4 x hx]
    simp only [Pi.add_apply]; ring
  · rintro r f hf ⟨f', h1, h2⟩
    refine ⟨r • f', Submodule.smul_mem _ _ h1, fun x hx => ?_⟩
    rw [Lam_smul r hf, h2 x hx]
    simp only [Pi.smul_apply, smul_eq_mul]; ring

end HR
#print axioms HR.byparts
#print axioms HR.Lam_top
