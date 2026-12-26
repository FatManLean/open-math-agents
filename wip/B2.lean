import B1
open B
theorem t0 : rep (fun i => decide (dot ((i : Int) :: va) vb 0 ≠ 1)) 13 1 = true := by decide +kernel
