import B1
open B
theorem t0 : rep (fun i => ldl 12 (mat 12 (i % 16))) 5 1 = true := by decide +kernel
