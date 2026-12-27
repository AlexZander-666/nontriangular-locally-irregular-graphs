import Three

/-! Executable checks only. No mathematical theorem depends on this module. -/

namespace P29.Checks

open P29.Three

abbrev V := Fin 3 × Bool

def part (x : V) : Part :=
  if x.1 = 0 then .a else if x.1 = 1 then .b else .z

def fixedMap : Row (Y := V) part .fixed := fun x ↦ x.val

def chain : SimpleGraph V where
  Adj x y := x.1 ≠ y.1 ∧ (x.1 = 1 ∨ y.1 = 1) ∧ x.2 = y.2
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel chain.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x.1 ≠ y.1 ∧ (x.1 = 1 ∨ y.1 = 1) ∧ x.2 = y.2))

def run (l r : Bool) : Bool :=
  search chain chain Prod.fst Prod.fst
    (fun x y ↦ (l = true ∧ x.1 = 0 ∧ y = x) ∨
      (r = true ∧ x.1 = 2 ∧ y = (x.1, !x.2))) fixedMap

#guard run false false
#guard run true false
#guard run false true
#guard !(run true true)

def isolated : SimpleGraph V := ⊥
instance : DecidableRel isolated.Adj := fun _ _ ↦ isFalse (fun h ↦ h)

#guard !(search isolated chain Prod.fst Prod.fst (fun _ _ ↦ False) fixedMap)
#guard !(search isolated isolated (fun _ ↦ 0) (fun _ ↦ 0)
  (fun x y ↦ (x = (0, true) ∨ x = (1, true)) ∧ y = (0, true)) fixedMap)
#guard search isolated isolated id id (fun _ _ ↦ False)
  (p := fun _ ↦ .fixed) (fun x ↦ x.val)
#guard !(search isolated isolated Prod.fst Prod.fst
  (fun x y ↦ x = (1, false) ∧ y.1 = 1) fixedMap)

end P29.Checks
