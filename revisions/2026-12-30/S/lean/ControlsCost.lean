import Envelope41
namespace P29.Profiles.G41
def report (n h t : ℕ) :=
  ((emit n h t).map fun c =>
    (digits c, List.ofFn (unpack n h t (amount h t) c)))
#eval report 4 3 1
#eval report 5 3 2
#eval (report 8 4 2).filter fun x => x.1.2.2.2.1+2*x.1.2.2.2.2 = 2
#guard fromOrder 4 == [(0,0,0,0,0)]
#guard fromOrder 5 == [(0,0,0,1,0),(1,0,0,0,0)]
#guard ((fromOrder 8).filter fun x => x.2.2.2.1+2*x.2.2.2.2 = 2) ==
  [(0,0,0,0,1),(0,0,0,2,0)]
/-- The spurious u₄ digit is outside the support when h=3. -/
def aliasCheck : Bool :=
  let a : Short 3 := (1,0,0,0,0)
  let b : Short 3 := (1,0,1,0,0)
  let f := unpack 5 3 2 (amount 3 2)
  (List.ofFn (f a) == List.ofFn (f b)) &&
    accepted 5 3 2 (amount 3 2) a && !(accepted 5 3 2 (amount 3 2) b)
#guard aliasCheck
#eval aliasCheck
#guard Three.pack ({2} : Finset ℕ) [0,1,2] == 4
#guard (Three.pack ({2} : Finset ℕ) [0,1,2] &&& Three.pack ({1,2} : Finset ℕ) [0,1,2]) == 4
end P29.Profiles.G41
