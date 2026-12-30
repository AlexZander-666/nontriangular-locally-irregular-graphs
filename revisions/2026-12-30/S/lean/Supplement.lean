import Canonical
import EightRows
import ExactCut
import Labelled

namespace P29.Profiles
open Eight
open scoped Classical

def Extended : Prop :=
  Original ∧
  (∀ n h t : ℕ, Params n h t →
    Nat.card (Opt n) = ∑ s : Profile n h t,
      (n.factorial / ∏ i, (s.val i).factorial) * L s.val) ∧
  (∀ n h t : ℕ, Params n h t → ∀ G : SimpleGraph (Fin n), MaximalLocal G →
    (Width.active (size Gᶜ) n).card ≤ 5) ∧
  (Params 8 4 2 ∧ Good 4 2 Eight.first ∧ Good 4 2 second ∧
    scores Eight.first ∧ scores second ∧ L Eight.first = 1 ∧ L second = 0)

theorem extended_result : Extended :=
  ⟨solveOriginal, fun _ _ _ p => labelled_count p,
   fun _ _ _ p G hg => (all_classes p G hg).1,
   parameters,screened.1,screened.2,same_scores.1,same_scores.2,L_first,L_second⟩

end P29.Profiles
