import Mathlib
open scoped Nat
namespace HF
/-- `T A α B β = ∫_0^∞ s^B e^{-β s} ∫_s^∞ r^A e^{-α r} dr ds` -/
def T (A : ℕ) (α : ℚ) (B : ℕ) (β : ℚ) : ℚ :=
  ((List.range (A + 1)).map fun i =>
    ((A ! / i ! : ℕ) : ℚ) * ((B + i)! : ℕ) / (α ^ (A - i + 1) * (α + β) ^ (B + i + 1))).sum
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
def d (i : ℕ) (α : ℚ) (j : ℕ) (β : ℚ) (m : ℕ) : ℚ :=
  2 / (2 * m + 1) * ((List.range (m + 1)).map fun q => ((2 * m + 1).choose (2 * q + 1) : ℚ) *
    (T (i + 1 + 2 * (m - q)) α (j + 2 + 2 * q) β + T (j + 1 + 2 * (m - q)) β (i + 2 + 2 * q) α)).sum
def V (A B : List T1) (m : ℕ) : ℚ :=
  (A.map fun a => (B.map fun b => a.1 * b.1 * d a.2.1 a.2.2 b.2.1 b.2.2 m).sum).sum
def s1 : List T1 := [(-1/10000, 0, 14/10), (3/5000, 0, 21/10), (129/5000, 0, 57/10), (1, 0, 85/10), (1147/10000, 0, 144/10)]
def s2 : List T1 := [(-527/5000, 0, 14/10), (-1601/5000, 0, 21/10), (60925043866430663548019065995447008813667824879491117913/60934828111562405867704759159038321401918744340480000000, 0, 57/10), (251/2000, 0, 85/10), (379/5000, 0, 144/10)]
def pp : List T1 := [(297/10000, 0, 1), (307/1000, 0, 2), (1, 0, 39/10), (3523/10000, 0, 81/10)]
def s11 := comb (mulL s1 s1)
def s22 := comb (mulL s2 s2)
def s12 := mulL s1 s2
def s1p := mulL s1 pp
def s2p := mulL s2 pp
def p2 := comb (mulL pp pp)
def N1 : ℚ := I1 (shL 2 s11)
def N2 : ℚ := I1 (shL 2 s22)
def Np : ℚ := I1 (shL 4 p2) / 3
def rho : List T1 := comb (scL (1/N1) s11 ++ scL (1/N2) s22 ++ scL (1/Np) (shL 2 p2))
def one : ℚ :=
  (I1 (shL 2 (comb (mulL (derL s1) (derL s1)))) / 2 - 9 * I1 (shL 1 s11)) / N1 +
  (I1 (shL 2 (comb (mulL (derL s2) (derL s2)))) / 2 - 9 * I1 (shL 1 s22)) / N2 +
  ((3 * I1 (shL 2 p2) + 2 * I1 (shL 3 (mulL pp (derL pp))) + I1 (shL 4 (mulL (derL pp) (derL pp)))) / 2
    - 9 * I1 (shL 3 p2)) / Np
def KK : ℚ :=
  V s11 s11 0 / (N1 * N1) + V s22 s22 0 / (N2 * N2) + 2 * V s12 s12 0 / (N1 * N2) +
  (2 * V (shL 2 s1p) s1p 0 - V s1p s1p 1) / (N1 * Np) +
  (2 * V (shL 2 s2p) s2p 0 - V s2p s2p 1) / (N2 * Np) +
  (2 * V (shL 4 p2) p2 0 + 2 * V (shL 2 p2) (shL 2 p2) 0 - 4 * V (shL 2 p2) p2 1 + V p2 p2 2) / (4 * (Np * Np))
def Etot : ℚ := 2 * one + V rho rho 0 - KK / 2
theorem orth12 : I1 (shL 2 s12) = 0 := by decide +kernel
theorem N1_pos : 0 < N1 := by decide +kernel
theorem N2_pos : 0 < N2 := by decide +kernel
theorem Np_pos : 0 < Np := by decide +kernel
theorem Etot_le : Etot ≤ -994593 / 10000 := by decide +kernel
end HF
#print axioms HF.Etot_le
