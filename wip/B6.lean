import B1
open B
theorem t0 : rep (fun i => ldl 25 (mat 25 (i % 16))) 3 1 = true := by decide +kernel
