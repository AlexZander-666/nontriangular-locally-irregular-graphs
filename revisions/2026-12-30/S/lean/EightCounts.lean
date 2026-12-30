import Ranking

namespace P29.Profiles.Eight
open P29.Orbits Finset

def first : Fin 8 → ℕ := ![1,2,1,2,2,0,0,0]
def second : Fin 8 → ℕ := ![1,2,1,3,0,1,0,0]

noncomputable def forced : Finset (Candidate first) :=
  (available first).filter fun e ↦ e.val.2.1 = 4

theorem forced_valid : ∀ v, degreeAt first forced v = need first v.1 := by decide +kernel

theorem saturated :
    ∀ v : Point first, v.1 = 4 → degreeAt first (available first) v = need first v.1 :=
  by decide +kernel

def lastPoint : Point second := ⟨5, ⟨0, by decide⟩⟩

theorem capacity_gap :
    degreeAt second (available second) lastPoint < need second lastPoint.1 := by decide +kernel

/-- For nested edge sets, equality of the degree at a vertex forces equality
of the sets of edges ending there, even if some edges start there as well. -/
theorem same_end {s : Fin 8 → ℕ} {A B : Finset (Candidate s)}
    (h : A ⊆ B) (v : Point s) (hd : degreeAt s A v = degreeAt s B v) :
    A.filter (fun e ↦ e.val.2 = v) = B.filter (fun e ↦ e.val.2 = v) := by
  have h₁ := card_le_card (filter_subset_filter (fun e ↦ e.val.1 = v) h)
  apply eq_of_subset_of_card_le (filter_subset_filter _ h)
  unfold degreeAt at hd
  omega

/-- Each point in class 5 uses every available cross edge. These edges
already fill all other demands. -/
theorem forced_eq (T : Real first) : T.val = forced := by
  have hs : forced ⊆ T.val := by
    intro e he
    obtain ⟨ha,hc⟩ := mem_filter.mp he
    have hd := (T.property e.val.2).trans (saturated e.val.2 hc).symm
    have hx := same_end (support_edges first T) e.val.2 hd
    have hm : e ∈ T.val.filter (fun f ↦ f.val.2 = e.val.2) := by
      rw [hx]
      exact mem_filter.mpr ⟨ha,rfl⟩
    exact (mem_filter.mp hm).1
  refine Subset.antisymm (fun e he ↦ ?_) hs
  have hd := (forced_valid e.val.2).trans (T.property e.val.2).symm
  have hx := same_end hs e.val.2 hd
  have hm : e ∈ forced.filter (fun f ↦ f.val.2 = e.val.2) := by
    rw [hx]
    exact mem_filter.mpr ⟨he,rfl⟩
  exact (mem_filter.mp hm).1

/-- The lone point in class 6 needs five distinct neighbors, but at most
four are available. -/
theorem empty_second (T : Real second) : False := by
  have hs := support_edges second T
  have h₁ := card_le_card (filter_subset_filter (fun e ↦ e.val.1 = lastPoint) hs)
  have h₂ := card_le_card (filter_subset_filter (fun e ↦ e.val.2 = lastPoint) hs)
  have h₃ := capacity_gap
  have h₄ := T.property lastPoint
  unfold degreeAt at h₃ h₄
  omega

theorem L_first : L first = 1 := by
  have he := Nat.card_congr (numbering first)
  rw [Nat.card_fin] at he
  rw [← he, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun T U ↦ Subtype.ext ((forced_eq T).trans (forced_eq U).symm)⟩,
    ⟨⟨forced, forced_valid⟩⟩⟩

theorem L_second : L second = 0 := by
  by_contra hn
  exact empty_second ((numbering second).symm ⟨0,Nat.pos_of_ne_zero hn⟩)

end P29.Profiles.Eight
