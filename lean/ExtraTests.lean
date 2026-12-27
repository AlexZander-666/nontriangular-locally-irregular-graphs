import Masked
import Rotation
import Stabilize

/-! Executable regression tests, outside the proof dependencies. -/

namespace P29.ExtraTests
open P29.Three

def empty (n : ℕ) : SimpleGraph (Fin n) := ⊥
instance (n : ℕ) : DecidableRel (empty n).Adj := fun _ _ ↦ isFalse (fun h ↦ h)

def line (n : ℕ) (f : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj x y := f x + 1 = f y ∨ f y + 1 = f x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by omega⟩

instance (n : ℕ) (f : Fin n → ℕ) : DecidableRel (line n f).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (f x + 1 = f y ∨ f y + 1 = f x))

def twoTriangles : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ x.val / 3 = y.val / 3
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance : DecidableRel twoTriangles.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ x.val / 3 = y.val / 3))

def hexagon : SimpleGraph (Fin 6) where
  Adj x y := (x.val + 1) % 6 = y.val ∨ (y.val + 1) % 6 = x.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by omega⟩
instance : DecidableRel hexagon.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x.val + 1) % 6 = y.val ∨ (y.val + 1) % 6 = x.val))

def both {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (expected : Bool) := autoSearch G H == expected && bitSearch G H == expected

#guard both (empty 0) (empty 0) true
#guard both (empty 1) (empty 1) true
#guard both (line 2 Fin.val) (empty 2) false
#guard both (line 5 Fin.val) (line 5 (fun x ↦ (x.val + 2) % 5)) true
#guard both hexagon twoTriangles false
#guard both hexagon hexagon true
#guard both twoTriangles twoTriangles true
#guard colorLoad .a 0 [1, 1, 1, 1, 1, 1] == 2
#guard colorLoad .z 2 [0, 1, 4, 2, 1] == 3
#guard pack ({1, 4} : Finset ℕ) [1, 2, 3, 4] == 9
#guard pack ({1, 3} : Finset ℕ) [1, 2, 3, 4] &&& pack {2, 4} [1, 2, 3, 4] == 0

end P29.ExtraTests
