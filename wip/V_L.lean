import V_J
import V_K
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### one sector: real form of the energy density and value functions -/

/-- energy density of one sector for real coefficients; `o` is the constant of the linear term `σ` -/
noncomputable def sqR (L m : ℕ) (r ka W R1 R2 q2 lam : ℝ) (g : ℝ → ℝ) (b : ℕ → ℝ) (σ : ℕ → ℝ) (c c' x1 x1' x2 x2' A A' B B' : ℕ → ℝ) (o : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc m L, (ka / 2 * c' l ^ 2 + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b l) * c l ^ 2) -
    lam * ∑ l ∈ Finset.Icc m L, ∑ k ∈ Finset.Icc m L, c l * c k * ms g m l k +
  (∑ l ∈ Finset.Icc m 1, (2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 +
      (1 / (4 * Real.pi) * (x1' l ^ 2 + (l * (l + 1)) / r ^ 2 * x1 l ^ 2) - 2 * R1 * (c l * x1 l)) +
      (1 / (4 * Real.pi) * (x2' l ^ 2 + (l * (l + 1)) / r ^ 2 * x2 l ^ 2) - 2 * R2 * (c l * x2 l)) +
      (1 / (4 * Real.pi) * (3 * A' l ^ 2 + B' l ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * B l ^ 2) -
        2 * q2 * (c l * (A l + B l))))) -
  ∑ l ∈ Finset.Icc m 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * c l ^ 2 else 0) + 2 * o * ∑ l ∈ Finset.Icc m L, σ l * c l

/-- a complex sector is the sum of two real ones -/
lemma sq_split (L : ℕ) (r ka W R1 R2 q2 lam : ℝ) (g : ℝ → ℝ) (b : ℕ → ℕ → ℝ) (σ : ℕ → ℝ) (c c' x1 x1' x2 x2' A A' B B' : ℤ → ℕ → ℂ) (s : ℤ) (o : ℝ) :
    sq L r ka W R1 R2 q2 lam g b c c' x1 x1' x2 x2' A A' B B' s + 2 * o * ∑ l ∈ Finset.Icc s.natAbs L, σ l * (c s l).re =
      sqR L s.natAbs r ka W R1 R2 q2 lam g (b s.natAbs) σ (fun l => (c s l).re) (fun l => (c' s l).re) (fun l => (x1 s l).re) (fun l => (x1' s l).re)
        (fun l => (x2 s l).re) (fun l => (x2' s l).re) (fun l => (A s l).re) (fun l => (A' s l).re) (fun l => (B s l).re) (fun l => (B' s l).re) o +
      sqR L s.natAbs r ka W R1 R2 q2 lam g (b s.natAbs) σ (fun l => (c s l).im) (fun l => (c' s l).im) (fun l => (x1 s l).im) (fun l => (x1' s l).im)
        (fun l => (x2 s l).im) (fun l => (x2' s l).im) (fun l => (A s l).im) (fun l => (A' s l).im) (fun l => (B s l).im) (fun l => (B' s l).im) 0 := by
  have n2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have m2 : ∀ z w : ℂ, (conj z * w).re = z.re * w.re + z.im * w.im := fun z w => by simp [Complex.mul_re]
  unfold sq sqR
  simp only [n2, m2]
  have e1 : ∀ (S : Finset ℕ) (f g : ℕ → ℝ), ∑ l ∈ S, f l + ∑ l ∈ S, g l = ∑ l ∈ S, (f l + g l) := fun S f g => Finset.sum_add_distrib.symm
  have a1 : ∑ l ∈ Finset.Icc s.natAbs L, (ka / 2 * ((c' s l).re ^ 2 + (c' s l).im ^ 2) + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b s.natAbs l) * ((c s l).re ^ 2 + (c s l).im ^ 2)) =
      ∑ l ∈ Finset.Icc s.natAbs L, (ka / 2 * (c' s l).re ^ 2 + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b s.natAbs l) * (c s l).re ^ 2) +
      ∑ l ∈ Finset.Icc s.natAbs L, (ka / 2 * (c' s l).im ^ 2 + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b s.natAbs l) * (c s l).im ^ 2) := by
    rw [e1]; exact Finset.sum_congr rfl fun l _ => by ring
  have a2 : ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, ((c s l).re * (c s k).re + (c s l).im * (c s k).im) * ms g s.natAbs l k =
      ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, (c s l).re * (c s k).re * ms g s.natAbs l k +
      ∑ l ∈ Finset.Icc s.natAbs L, ∑ k ∈ Finset.Icc s.natAbs L, (c s l).im * (c s k).im * ms g s.natAbs l k := by
    rw [e1]; exact Finset.sum_congr rfl fun l _ => by rw [e1]; exact Finset.sum_congr rfl fun k _ => by ring
  have a4 : ∑ l ∈ Finset.Icc s.natAbs 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * ((c s l).re ^ 2 + (c s l).im ^ 2) else 0) =
      ∑ l ∈ Finset.Icc s.natAbs 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * (c s l).re ^ 2 else 0) +
      ∑ l ∈ Finset.Icc s.natAbs 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * (c s l).im ^ 2 else 0) := by
    rw [e1]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [a1, a2, a4]
  have a3 : ∀ F G H : ℕ → ℝ, (∀ l, F l = G l + H l) → ∑ l ∈ Finset.Icc s.natAbs 1, F l = ∑ l ∈ Finset.Icc s.natAbs 1, G l + ∑ l ∈ Finset.Icc s.natAbs 1, H l := fun F G H h => by
    rw [e1]; exact Finset.sum_congr rfl fun l _ => h l
  rw [a3 _ (fun l => 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * (c s l).re ^ 2 +
      (1 / (4 * Real.pi) * ((x1' s l).re ^ 2 + (l * (l + 1)) / r ^ 2 * (x1 s l).re ^ 2) - 2 * R1 * ((c s l).re * (x1 s l).re)) +
      (1 / (4 * Real.pi) * ((x2' s l).re ^ 2 + (l * (l + 1)) / r ^ 2 * (x2 s l).re ^ 2) - 2 * R2 * ((c s l).re * (x2 s l).re)) +
      (1 / (4 * Real.pi) * (3 * (A' s l).re ^ 2 + (B' s l).re ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * (B s l).re ^ 2) -
        2 * q2 * ((c s l).re * ((A s l).re + (B s l).re))))
    (fun l => 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * (c s l).im ^ 2 +
      (1 / (4 * Real.pi) * ((x1' s l).im ^ 2 + (l * (l + 1)) / r ^ 2 * (x1 s l).im ^ 2) - 2 * R1 * ((c s l).im * (x1 s l).im)) +
      (1 / (4 * Real.pi) * ((x2' s l).im ^ 2 + (l * (l + 1)) / r ^ 2 * (x2 s l).im ^ 2) - 2 * R2 * ((c s l).im * (x2 s l).im)) +
      (1 / (4 * Real.pi) * (3 * (A' s l).im ^ 2 + (B' s l).im ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * (B s l).im ^ 2) -
        2 * q2 * ((c s l).im * ((A s l).im + (B s l).im))))
    fun l => by simp only [Complex.add_re, Complex.add_im]; ring]
  ring

end HR

#print axioms HR.sq_split
