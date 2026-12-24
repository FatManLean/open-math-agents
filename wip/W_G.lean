import Mathlib
import W_F
open MeasureTheory Set Real
open scoped Nat

namespace HF
abbrev T1 := ℚ × ℕ × ℚ
def mulL (A B : List T1) : List T1 :=
  A.flatMap fun a => B.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def ins (t : T1) : List T1 → List T1
  | [] => [t]
  | u :: L => if t.2 = u.2 then (t.1 + u.1, u.2) :: L else u :: ins t L
def comb (A : List T1) : List T1 := A.foldr ins []
def shL (j : ℕ) (A : List T1) : List T1 := A.map fun a => (a.1, a.2.1 + j, a.2.2)
def scL (c : ℚ) (A : List T1) : List T1 := A.map fun a => (c * a.1, a.2.1, a.2.2)
def derL (A : List T1) : List T1 := A.map fun a => (-(a.1 * a.2.2), a.2.1, a.2.2)
def I1 (A : List T1) : ℚ := (A.map fun a => a.1 * ((a.2.1 ! : ℕ) : ℚ) / a.2.2 ^ (a.2.1 + 1)).sum
def V (A B : List T1) (m : ℕ) : ℚ :=
  (A.map fun a => (B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum).sum
def PosL (A : List T1) : Prop := ∀ a ∈ A, 0 < a.2.2
def Pow0 (A : List T1) : Prop := ∀ a ∈ A, a.2.1 = 0

noncomputable def tm (a : T1) (r : ℝ) : ℝ := (a.1 : ℝ) * (r ^ a.2.1 * exp (-(a.2.2 : ℝ) * r))
noncomputable def ev (A : List T1) (r : ℝ) : ℝ := (A.map fun a => tm a r).sum

lemma ev_nil (r : ℝ) : ev [] r = 0 := rfl
lemma ev_cons (a : T1) (A : List T1) (r : ℝ) : ev (a :: A) r = tm a r + ev A r := by
  simp [ev]
lemma ev_append (A B : List T1) (r : ℝ) : ev (A ++ B) r = ev A r + ev B r := by
  simp [ev]
lemma ev_mulL (A B : List T1) (r : ℝ) : ev (mulL A B) r = ev A r * ev B r := by
  induction A with
  | nil => simp [mulL, ev]
  | cons a A ih =>
    have h : mulL (a :: A) B = (B.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) ++ mulL A B := by
      simp [mulL]
    rw [h, ev_append, ih, ev_cons, add_mul]
    congr 1
    clear h ih
    induction B with
    | nil => simp [ev]
    | cons b B ih =>
      rw [List.map_cons, ev_cons, ev_cons, ih, mul_add]
      congr 1
      unfold tm
      push_cast
      rw [pow_add, show -((a.2.2 : ℝ) + b.2.2) * r = -(a.2.2 : ℝ) * r + -(b.2.2 : ℝ) * r by ring, exp_add]
      ring
lemma ev_ins (t : T1) (A : List T1) (r : ℝ) : ev (ins t A) r = tm t r + ev A r := by
  induction A with
  | nil => simp [ins, ev]
  | cons u A ih =>
    unfold ins
    split_ifs with h
    · rw [ev_cons, ev_cons]
      unfold tm
      rw [h]
      push_cast
      ring
    · rw [ev_cons, ev_cons, ih]
      ring
lemma ev_comb (A : List T1) (r : ℝ) : ev (comb A) r = ev A r := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have : comb (a :: A) = ins a (comb A) := rfl
    rw [this, ev_ins, ih, ev_cons]
lemma ev_shL (j : ℕ) (A : List T1) (r : ℝ) : ev (shL j A) r = r ^ j * ev A r := by
  induction A with
  | nil => simp [shL, ev]
  | cons a A ih =>
    have : shL j (a :: A) = (a.1, a.2.1 + j, a.2.2) :: shL j A := rfl
    rw [this, ev_cons, ev_cons, ih, mul_add]
    congr 1
    unfold tm
    rw [pow_add]
    ring
lemma ev_scL (c : ℚ) (A : List T1) (r : ℝ) : ev (scL c A) r = c * ev A r := by
  induction A with
  | nil => simp [scL, ev]
  | cons a A ih =>
    have : scL c (a :: A) = (c * a.1, a.2.1, a.2.2) :: scL c A := rfl
    rw [this, ev_cons, ev_cons, ih, mul_add]
    congr 1
    unfold tm
    push_cast
    ring
lemma ev_cont (A : List T1) : Continuous (ev A) := by
  induction A with
  | nil => exact continuous_const
  | cons a A ih =>
    have : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    rw [this]
    refine Continuous.add ?_ ih
    unfold tm; fun_prop
lemma ev_deriv (A : List T1) (h : Pow0 A) (r : ℝ) : HasDerivAt (ev A) (ev (derL A) r) r := by
  induction A with
  | nil => exact hasDerivAt_const r 0
  | cons a A ih =>
    have e : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    have e2 : derL (a :: A) = (-(a.1 * a.2.2), a.2.1, a.2.2) :: derL A := rfl
    have ha : a.2.1 = 0 := h a (by simp)
    rw [e, e2, ev_cons]
    refine HasDerivAt.add ?_ (ih fun b hb => h b (by simp [hb]))
    unfold tm
    simp only [ha, pow_zero, one_mul]
    have h1 := (((hasDerivAt_id r).const_mul (-(a.2.2 : ℝ))).exp).const_mul (a.1 : ℝ)
    refine HasDerivAt.congr_deriv h1 ?_
    show (a.1 : ℝ) * (exp (-(a.2.2 : ℝ) * r) * (-(a.2.2 : ℝ) * 1)) = _
    push_cast
    ring

lemma pos_tail {a : T1} {A : List T1} (h : PosL (a :: A)) : PosL A := fun b hb => h b (by simp [hb])
lemma pos_shL (j : ℕ) {A : List T1} (h : PosL A) : PosL (shL j A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_mulL {A B : List T1} (hA : PosL A) (hB : PosL B) : PosL (mulL A B) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact add_pos (hA a ha) (hB c hc)
lemma pos_derL {A : List T1} (h : PosL A) : PosL (derL A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_scL (c : ℚ) {A : List T1} (h : PosL A) : PosL (scL c A) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact h a ha
lemma pos_append {A B : List T1} (hA : PosL A) (hB : PosL B) : PosL (A ++ B) := by
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · exact hA b h
  · exact hB b h
lemma pos_ins {t : T1} {A : List T1} (ht : 0 < t.2.2) (h : PosL A) : PosL (ins t A) := by
  induction A with
  | nil => intro b hb; simp only [ins, List.mem_singleton] at hb; rw [hb]; exact ht
  | cons u A ih =>
    unfold ins
    split_ifs with he
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h u (by simp)
      · exact h b (by simp [hb])
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h b (by simp)
      · exact ih (pos_tail h) b hb
lemma pos_comb {A : List T1} (h : PosL A) : PosL (comb A) := by
  induction A with
  | nil => intro b hb; simp [comb] at hb
  | cons a A ih => exact pos_ins (h a (by simp)) (ih (pos_tail h))

/-- one-dimensional radial integral -/
lemma int1 (A : List T1) (h : PosL A) :
    IntegrableOn (ev A) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), ev A r = I1 A := by
  induction A with
  | nil => exact ⟨by simpa [ev] using integrableOn_zero, by simp [ev, I1]⟩
  | cons a A ih =>
    obtain ⟨i1, i2⟩ := ih (pos_tail h)
    have ha : (0 : ℝ) < a.2.2 := by exact_mod_cast h a (by simp)
    have e : ev (a :: A) = fun r => tm a r + ev A r := funext fun r => ev_cons a A r
    have j1 : IntegrableOn (tm a) (Ioi 0) := (integrable_pow_exp a.2.1 ha).const_mul _
    have j2 : ∫ r in Ioi (0 : ℝ), tm a r = (a.1 : ℝ) * (a.2.1 ! / (a.2.2 : ℝ) ^ (a.2.1 + 1)) := by
      unfold tm
      rw [integral_const_mul, int_pow_exp a.2.1 ha]
    refine ⟨by rw [e]; exact j1.add i1, ?_⟩
    have e3 : I1 (a :: A) = a.1 * ((a.2.1 ! : ℕ) : ℚ) / a.2.2 ^ (a.2.1 + 1) + I1 A := by simp [I1]
    rw [e, integral_add j1 i1, j2, i2, e3]
    push_cast
    ring

lemma vol_ball : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

lemma dim3 : Module.finrank ℝ E3 = 3 := by simp

/-- radial integrals in space from a one-dimensional list -/
lemma rad_gen (f : ℝ → ℝ) (A : List T1) (h : PosL A) (hf : ∀ r : ℝ, 0 < r → r ^ 2 * f r = ev A r) :
    Integrable (fun x : E3 => f ‖x‖) ∧ ∫ x : E3, f ‖x‖ = 4 * π * I1 A := by
  obtain ⟨i1, i2⟩ := int1 A h
  have e : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y) (ev A) (Ioi 0) := by
    intro y hy
    simp only [dim3, smul_eq_mul]
    exact hf y hy
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure E3)]
    exact (integrableOn_congr_fun e measurableSet_Ioi).2 i1
  · rw [integral_fun_norm_addHaar (volume : Measure E3) f, setIntegral_congr_fun measurableSet_Ioi e, i2, vol_ball,
      dim3]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

lemma rad (A : List T1) (h : PosL A) :
    Integrable (fun x : E3 => ev A ‖x‖) ∧ ∫ x : E3, ev A ‖x‖ = 4 * π * I1 (shL 2 A) :=
  rad_gen (ev A) (shL 2 A) (pos_shL 2 h) fun r _ => (ev_shL 2 A r).symm

lemma rad_inv (A : List T1) (h : PosL A) :
    Integrable (fun x : E3 => ev A ‖x‖ / ‖x‖) ∧ ∫ x : E3, ev A ‖x‖ / ‖x‖ = 4 * π * I1 (shL 1 A) :=
  rad_gen (fun r => ev A r / r) (shL 1 A) (pos_shL 1 h) fun r hr => by
    rw [ev_shL]; field_simp

lemma ev_memLp (A : List T1) (h : PosL A) : MemLp (fun x : E3 => ev A ‖x‖) 2 := by
  have hc : Continuous fun x : E3 => ev A ‖x‖ := (ev_cont A).comp continuous_norm
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (rad (mulL A A) (pos_mulL h h)).1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ev_mulL, sq]

namespace Pair
lemma add {F G : E3 × E3 → ℝ} {v w : ℝ} (h : Pair F v) (k : Pair G w) : Pair (fun z => F z + G z) (v + w) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩
lemma smul {F : E3 × E3 → ℝ} {v : ℝ} (c : ℝ) (h : Pair F v) : Pair (fun z => c * F z) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
lemma congr {F G : E3 × E3 → ℝ} {v w : ℝ} (h : Pair F v) (e : ∀ z, G z = F z) (e' : w = v) : Pair G w := by
  have : G = F := funext e
  rw [this, e']; exact h
lemma zero : Pair (fun _ => 0) 0 := ⟨integrable_zero _ _ _, by simp⟩
lemma swap {F : E3 × E3 → ℝ} {v : ℝ} (h : Pair F v) : Pair (fun z => F (z.2, z.1)) v := by
  have mp : MeasurePreserving (Prod.swap : E3 × E3 → E3 × E3) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  refine ⟨h.1.swap, ?_⟩
  have := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) F
  rw [← h.2, ← this]
  rfl
end Pair

/-- two-electron integrals of products of lists -/
theorem pair_V (A B : List T1) (hA : PosL A) (hB : PosL B) (m : ℕ) (hm : m ≤ 2) :
    Pair (fun z => ev A ‖z.1‖ * ev B ‖z.2‖ * ((dist z.1 z.2) ^ (2 * m) / dist z.1 z.2))
      (8 * π ^ 2 * V A B m) := by
  induction A with
  | nil => exact Pair.zero.congr (fun z => by simp [ev]) (by simp [V])
  | cons a A ih =>
    have h1 : Pair (fun z => tm a ‖z.1‖ * ev B ‖z.2‖ * ((dist z.1 z.2) ^ (2 * m) / dist z.1 z.2))
        (8 * π ^ 2 * ((B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum : ℚ)) := by
      clear ih
      induction B with
      | nil => exact Pair.zero.congr (fun z => by simp [ev]) (by simp)
      | cons b B ih =>
        have h2 := (pair_base a.2.1 b.2.1 m hm (hA a (by simp)) (hB b (by simp))).smul ((a.1 : ℝ) * b.1)
        refine (h2.add (ih (pos_tail hB))).congr (fun z => ?_) ?_
        · rw [ev_cons]; unfold tm bf; ring
        · rw [List.map_cons, List.sum_cons]; push_cast; ring
    refine (h1.add (ih (pos_tail hA))).congr (fun z => ?_) ?_
    · rw [ev_cons]; ring
    · have : V (a :: A) B m = (B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum + V A B m := by
        simp [V]
      rw [this]; push_cast; ring
end HF
#print axioms HF.pair_V
