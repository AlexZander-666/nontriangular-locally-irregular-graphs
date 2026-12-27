import Scan
open P29.Scan

example : first 3 1 = 2 := by decide +kernel
example : answer 3 1 4 = 3 := by decide +kernel
example : answer 3 2 6 = 4 := by decide +kernel
example : test 4 3 17 = true := by decide +kernel
example : answer 4 3 17 = 10 := by decide +kernel
example : answer 4 2 14 = 9 := by decide +kernel
example : answer 5 4 36 = 19 := by decide +kernel
example : first 7 2 = 4 := by decide +kernel
example : 1 ∈ candidates 7 2 4 := by decide +kernel
example : test 7 2 82 = false := by decide +kernel
example : answer 7 2 82 = 43 := by decide +kernel
