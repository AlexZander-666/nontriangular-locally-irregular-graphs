import Pruning41
import Control41
import Controls
import ExtraTests

/-! Boundary statements and executable controls on the new return value. -/
namespace P29.Profiles
open Orbits

theorem one_active {n : ℕ} (s : Fin n → ℕ)
    (i : Active s (need s)) (only : ∀ j : Active s (need s), j = i) : L s = 0 :=
  have noEdge (e : Candidate (aSize s (need s))) : False :=
    e.property.ne ((only _).trans (only _).symm)
  have impossible (r : ActiveRow s) : False :=
    have emp : r.val = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ => noEdge e
    have he := r.property ⟨i,⟨0,i.property.1⟩⟩
    have zero : 0 = need s i.val := by
      rw [emp] at he; simpa only [degreeAt,Finset.filter_empty,Finset.card_empty,add_zero] using he
    i.property.2.ne zero
  Nat.eq_zero_of_not_pos fun pos => impossible ((activeNumber s).symm ⟨0,pos⟩)

end P29.Profiles

namespace P29.ReturnChecks
open Three Controls P29.Small ExtraTests

local instance adj (n m : ℕ) : DecidableRel (graph n m).Adj :=
  fun i j => inferInstanceAs (Decidable (edge m i j = true))

def pins (right : Bool) (x y : Fin 6) : Prop :=
  (x.val < 2 ∨ (right = true ∧ 4 ≤ x.val)) ∧ y = x

instance decPins (right : Bool) : DecidableRel (pins right) :=
  fun _ _ => by unfold pins; infer_instance

def result (right : Bool) :=
  recover (graph 6 8466) (graph 6 4626) hue hue (pins right) emptyRow

#guard (result true).isNone
#guard (result false).map (fun f => (List.finRange 6).map f) == some [0,1,2,3,5,4]
#guard (actualMap (empty 0) (empty 0)).isSome
#guard (actualMap hexagon twoTriangles).isNone

end P29.ReturnChecks
