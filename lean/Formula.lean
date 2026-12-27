import Ranking
import Size
import PartitionRow

namespace P29.Profiles
open Orbits SimpleGraph
open scoped Classical
variable {n h t : ℕ}

theorem formula (p : Params n h t) :
    N n = ∑ s : Profile n h t, partitionSum s.val (need s.val) :=
  (orbit_count p).trans (Finset.sum_congr rfl fun s _ => row_formula s.1 (need s.1))

theorem answer (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, ∃ p : Params n h t,
      (∀ G : SimpleGraph (Fin n), MaximalLocal G ↔
        ∃ s : Profile n h t, ∃ i : Fin (L s.val), Nonempty ((build p s i).val ≃g G)) ∧
      (∀ G H : SimpleGraph (Fin n), ∀ part : Fin n → Three.Part,
        Nonempty (G ≃g H) ↔
        Three.sizes (Three.degreeColor Gᶜ) = Three.sizes (Three.degreeColor Hᶜ) ∧
        ∃ f : Three.Row (Y := Fin n) part .fixed, Three.Hit Gᶜ Hᶜ
          (Three.degreeColor Gᶜ) (Three.degreeColor Hᶜ) (fun _ _ => False) f) ∧
      N n = ∑ s : Profile n h t, partitionSum s.val (need s.val) := by
  obtain ⟨h,t,p⟩ := params_exist hn nt
  refine ⟨h,t,p,exhaustive p,fun G H part => ?_,formula p⟩
  simpa only [compl_compl,eq_self_iff_true,true_and] using Three.original_iff Gᶜ Hᶜ part
end P29.Profiles
