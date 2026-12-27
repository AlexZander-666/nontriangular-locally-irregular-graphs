import Three

/-! # Fixing images in full classes before running the three tables -/

namespace P29.Three

open SimpleGraph

variable {X Y C : Type*} (G : SimpleGraph X) (H : SimpleGraph Y) (c : X → C) (d : Y → C)

/-- Vertices in a full class have only their classmates as neighbors. -/
def Closed (full : C → Prop) : Prop :=
  ∀ x, full (c x) → ∀ y, G.Adj x y ↔ x ≠ y ∧ c x = c y

variable [Fintype X] [Fintype Y]

/-- Prescribing any color-preserving injection on closed classes is harmless. -/
theorem force_full (full : C → Prop) (f : X → Y)
    (gc : Closed G c full) (hc : Closed H d full)
    (col : ∀ x, full (c x) → d (f x) = c x)
    (inj : ∀ x y, full (c x) → full (c y) → f x = f y → x = y) :
    Witness G H c d (fun x y ↦ full (c x) ∧ y = f x) ↔
      Witness G H c d (fun _ _ ↦ False) := by
  classical
  constructor
  · rintro ⟨e, h, _⟩
    exact ⟨e, h, fun _ _ h ↦ h.elim⟩
  rintro ⟨e, h, _⟩
  let g := fun x ↦ if full (c x) then f x else e x
  have hg (x) : d (g x) = c x := by
    unfold g
    split
    · exact col x ‹_›
    · exact h x
  have gi : Function.Injective g := by
    intro x y eq
    have ce := (hg x).symm.trans ((congrArg d eq).trans (hg y))
    by_cases hx : full (c x)
    · have hy : full (c y) := ce ▸ hx
      exact inj x y hx hy (by simpa only [g, if_pos hx, if_pos hy] using eq)
    · have hy : ¬full (c y) := ce ▸ hx
      exact e.injective (by simpa only [g, if_neg hx, if_neg hy] using eq)
  have onFull (x y) (hx : full (c x)) : H.Adj (g x) (g y) ↔ G.Adj x y := by
    rw [hc _ (by rw [hg]; exact hx) _, gc _ hx _, hg, hg, ne_eq, ne_eq, gi.eq_iff]
  have adj (x y) : H.Adj (g x) (g y) ↔ G.Adj x y := by
    by_cases hx : full (c x)
    · exact onFull x y hx
    by_cases hy : full (c y)
    · exact ⟨fun a ↦ ((onFull y x hy).mp a.symm).symm,
        fun a ↦ ((onFull y x hy).mpr a.symm).symm⟩
    simpa only [g, if_neg hx, if_neg hy] using (e.map_adj_iff (v := x) (w := y))
  let E := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨gi, Fintype.card_congr e.toEquiv⟩)
  refine ⟨⟨E, fun {x y} ↦ adj x y⟩, hg, ?_⟩
  rintro x _ ⟨hx, rfl⟩
  exact if_pos hx

variable [DecidableRel G.Adj]

theorem full_closed [DecidableEq X]
    (clique : ∀ x y, x ≠ y → degreeColor G x = degreeColor G y → G.Adj x y) :
    Closed G (degreeColor G) (fun i ↦ sizes (degreeColor G) i = i) := by
  classical
  intro x full y
  let s := Finset.univ.filter fun z ↦ degreeColor G z = degreeColor G x
  have size : s.card = G.degree x + 1 := by
    change count (fun z ↦ degreeColor G z = degreeColor G x) = G.degree x + 1 at full
    unfold count at full
    rw [Fintype.card_subtype] at full
    exact full
  have sub : s ⊆ insert x (G.neighborFinset x) := by
    intro z hz
    by_cases xz : x = z
    · exact Finset.mem_insert.mpr (.inl xz.symm)
    exact Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr
      (clique x z xz (Finset.mem_filter.mp hz).2.symm)))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, size])
  constructor
  · intro a
    have hy : y ∈ s := eq.symm ▸ Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr a)
    exact ⟨a.ne, (Finset.mem_filter.mp hy).2.symm⟩
  · exact fun h ↦ clique x y h.1 h.2

end P29.Three
