import W_I
open OMA.S_hartree_fock_binds_a_negative_atomic_ion
namespace HF
def s1 : List T1 := [(-1/10000, 0, 14/10), (3/5000, 0, 21/10), (129/5000, 0, 57/10), (1, 0, 85/10), (1147/10000, 0, 144/10)]
def s2 : List T1 := [(-527/5000, 0, 14/10), (-1601/5000, 0, 21/10), (60925043866430663548019065995447008813667824879491117913/60934828111562405867704759159038321401918744340480000000, 0, 57/10), (251/2000, 0, 85/10), (379/5000, 0, 144/10)]
def s3 : List T1 := [(297/10000, 0, 1), (307/1000, 0, 2), (1, 0, 39/10), (3523/10000, 0, 81/10)]
def M1 : ℚ := I1 (shL 2 (comb (mulL s1 s1)))
def M2 : ℚ := I1 (shL 2 (comb (mulL s2 s2)))
def Mp : ℚ := I1 (shL 4 (comb (mulL s3 s3))) / 3
theorem orth12 : I1 (shL 2 (mulL s1 s2)) = 0 := by decide +kernel
theorem M1_pos : 0 < M1 := by decide +kernel
theorem M2_pos : 0 < M2 := by decide +kernel
theorem Mp_pos : 0 < Mp := by decide +kernel
theorem Etot_le : Etot s1 s2 s3 M1 M2 Mp ≤ -994593 / 10000 := by decide +kernel
theorem pos1 : PosL s1 := by unfold PosL; decide +kernel
theorem pos2 : PosL s2 := by unfold PosL; decide +kernel
theorem pos3 : PosL s3 := by unfold PosL; decide +kernel
theorem pow1 : Pow0 s1 := by unfold Pow0; decide +kernel
theorem pow2 : Pow0 s2 := by unfold Pow0; decide +kernel
theorem pow3 : Pow0 s3 := by unfold Pow0; decide +kernel
end HF

theorem H2 : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H2 := by
  obtain ⟨φ, g, h1, h2⟩ := HF.energy HF.pos1 HF.pos2 HF.pos3 HF.pow1 HF.pow2 HF.pow3 HF.M1_pos HF.M2_pos HF.Mp_pos
    rfl rfl rfl HF.orth12
  refine ⟨φ, g, h1, ?_⟩
  rw [h2]
  have := (Rat.cast_le (K := ℝ)).2 HF.Etot_le
  refine this.trans (le_of_eq ?_)
  push_cast
  ring
#print axioms H2
