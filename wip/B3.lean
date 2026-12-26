import B1
open B
theorem t0 : rep (fun i => decide (dotN (i :: na) nb 0 ≠ 1)) 13 1 = true := by decide +kernel
