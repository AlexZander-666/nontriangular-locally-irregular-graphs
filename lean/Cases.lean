import DP

namespace P29.DP.Check

def w (_ : Bool) (_ : Unit) : ℤ := 1
def target (_ : Unit) : ℤ := 1
def labels : List Bool := [false, true]
theorem distinct : labels.Nodup := by simp [labels]
example : count w labels target = 2 := by decide +kernel
example : count w labels (fun _ ↦ -1) = 0 := by decide +kernel
example : count w labels (fun _ ↦ 3) = 0 := by decide +kernel
example : count w [] target = 0 := by decide +kernel
example : count w [] 0 = 1 := by decide +kernel
example : count (fun (_ : Bool) (_ : Fin 0) ↦ (0 : ℤ)) [] 0 = 1 := by decide +kernel

def fetch (i : Fin 2) : Choice w labels target :=
  unrank distinct (Fin.cast (show count w labels target = 2 by decide +kernel).symm i)

example : (fetch 0).val = {true} := by decide +kernel
example : (fetch 1).val = {false} := by decide +kernel
example : (rank distinct (fetch 0)).val = 0 := by decide +kernel
example : (rank distinct (fetch 1)).val = 1 := by decide +kernel

def edges : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]
def matrix : (Bool × Bool) → (Bool ⊕ Bool) → ℤ :=
  incidence (fun e ↦ Sum.inl e.1) (fun e ↦ Sum.inr e.2)

example : count matrix edges (fun _ ↦ 1) = 2 := by decide +kernel

end P29.DP.Check
