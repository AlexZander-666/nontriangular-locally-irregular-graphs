import Formula
import Active
import Force
import AutoIso

open P29.Orbits SimpleGraph
open scoped Classical

namespace P29.Profiles
variable {n h t : ℕ}

noncomputable def term (s : Fin n → ℕ) : ℕ :=
  partitionSum (aSize s (need s)) (aNeed s (need s))

theorem active_count (p : Params n h t) :
    N n = ∑ s : Profile n h t, term s.val :=
  (orbit_count p).trans (Finset.sum_congr rfl fun s _ => active_formula s.1 (need s.1))

theorem all_classes (p : Params n h t) (G : SimpleGraph (Fin n)) (hg : MaximalLocal G) :
    (Width.active (size Gᶜ) n).card ≤ 5 ∧
    ∀ i : ℕ, i ≤ h-5 → size Gᶜ i = (i : ℤ) := by
  have ht := p.pos
  have hh := p.height
  obtain ⟨k,rfl⟩ := (show ∃ k, h = k+2 from ⟨h-2,by omega⟩)
  obtain ⟨cl,he⟩ := (min_iff p Gᶜ).mp ((optimize_iff G).mp hg)
  have hw := Width.graph_five Gᶜ k t (by omega) cl p.card_int he
  rw [Fintype.card_fin] at hw
  exact ⟨hw.1,hw.2.2⟩

/-- No scalar optimality, feasibility, graph-existence or group-action oracle is assumed. -/
theorem classification (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, ∃ p : Params n h t,
      target h t = Scan.answer h t (base h t) ∧
      (∃ G : SimpleGraph (Fin n), MaximalLocal G) ∧
      (∀ G : SimpleGraph (Fin n), MaximalLocal G ↔
        Local G ∧ (G.edgeFinset.card : ℤ) = n.choose 2 - target h t) ∧
      (∀ G : SimpleGraph (Fin n), MaximalLocal G →
        (Width.active (size Gᶜ) n).card ≤ 5 ∧
        ∀ i : ℕ, i ≤ h-5 → size Gᶜ i = (i : ℤ)) ∧
      (∀ G : SimpleGraph (Fin n), MaximalLocal G ↔
        ∃ s : Profile n h t, ∃ i : Fin (L s.val), Nonempty ((build p s i).val ≃g G)) ∧
      (∀ s : Profile n h t, Nonempty (Real s.val ≃ Fin (L s.val))) ∧
      (∀ G H : SimpleGraph (Fin n), ∀ [_dG : DecidableRel G.Adj] [_dH : DecidableRel H.Adj],
        Three.autoSearch G H = true ↔ Nonempty (G ≃g H)) ∧
      N n = ∑ s : Profile n h t, term s.val := by
  obtain ⟨h,t,p⟩ := params_exist hn nt
  have ht := p.pos
  have hd := p.lt
  exact ⟨h,t,p,(Scan.answer_eq (by omega) (by omega)).symm,attainment p,max_iff p,
    all_classes p,exhaustive p,fun s => ⟨numbering s.val⟩,fun G H _ _ =>
      Three.autoSearch_iff G H,active_count p⟩
end P29.Profiles
#print axioms P29.Profiles.classification
