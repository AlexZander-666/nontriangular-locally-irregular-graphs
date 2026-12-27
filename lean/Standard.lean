import Three
import Graph
import Row
import Mathlib.Data.Fintype.BigOperators

/-! # Standard class-labeled graphs and the product of the class permutation groups -/

namespace P29.Standard

open SimpleGraph Finset P29.Orbits
open scoped Classical

noncomputable section

variable {J : Type} (s : J → ℕ) (label : J → ℕ)



def classEquiv (i : J) : Fin (s i) ≃ {x : Point s // x.1 = i} where
  toFun j := ⟨⟨i, j⟩, rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, z⟩, h⟩
    change k = i at h
    subst k
    rfl

theorem acts_by_classes (e : Point s ≃ Point s) (h : ∀ x, (e x).1 = x.1) :
    ∃ σ : Gamma s, ∀ x, (Equiv.sigmaCongrRight σ) x = e x := by
  let E (i : J) : {x : Point s // x.1 = i} ≃ {x : Point s // x.1 = i} :=
    e.subtypeEquiv (fun x ↦ by rw [h])
  let σ : Gamma s := fun i ↦ ((classEquiv s i).trans (E i)).trans (classEquiv s i).symm
  refine ⟨σ, ?_⟩
  rintro ⟨i, j⟩
  exact congrArg Subtype.val ((classEquiv s i).apply_symm_apply (E i (classEquiv s i j)))

variable [Fintype J] [LinearOrder J]

theorem size (i : J) : (univ.filter fun x : Point s ↦ x.1 = i).card = s i := by
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_congr (classEquiv s i)).symm

def Color (x : Point s) := label x.1

omit [LinearOrder J] in
theorem iso_iff_perms (inj : Function.Injective label)
    (G H : SimpleGraph (Point s)) (g : Realizes G (Color s label)) (h : Realizes H (Color s label)) :
    Nonempty (G ≃g H) ↔
      ∃ σ : Gamma s, ∀ x y, H.Adj (Equiv.sigmaCongrRight σ x) (Equiv.sigmaCongrRight σ y) ↔
        G.Adj x y := by
  constructor
  · rintro ⟨e⟩
    have left := ((realizes_iff _ _).mp g).2
    have right := ((realizes_iff _ _).mp h).2
    have pres (x : Point s) : (e x).1 = x.1 := by
      apply inj
      change Color s label (e x) = Color s label x
      exact (congrFun right (e x)).trans
        ((congrArg Nat.succ (e.degree_eq x)).trans (congrFun left x).symm)
    obtain ⟨σ, eq⟩ := acts_by_classes s e.toEquiv pres
    exact ⟨σ, fun x y ↦ by rw [eq, eq]; exact e.map_adj_iff⟩
  · rintro ⟨σ, eq⟩
    exact ⟨⟨Equiv.sigmaCongrRight σ, fun {x y} ↦ eq x y⟩⟩

variable {s} {needs : J → ℕ}

def graph (T : Row s needs) : SimpleGraph (Point s) where
  Adj x y := (x.1 = y.1 ∧ x ≠ y) ∨
    (∃ h : x.1 < y.1, (⟨(x,y), h⟩ : Candidate s) ∈ T.val) ∨
    (∃ h : y.1 < x.1, (⟨(y,x), h⟩ : Candidate s) ∈ T.val)
  symm := ⟨by
    rintro x y (⟨h, ne⟩ | a | b)
    · exact Or.inl ⟨h.symm, Ne.symm ne⟩
    · exact Or.inr (.inr a)
    · exact Or.inr (.inl b)⟩
  loopless := ⟨fun _ ↦ by simp⟩

def encode (H : SimpleGraph (Point s)) : Finset (Candidate s) :=
  univ.filter (fun e ↦ H.Adj e.val.1 e.val.2)

@[simp] theorem mem_encode (H : SimpleGraph (Point s)) (e : Candidate s) :
    e ∈ encode H ↔ H.Adj e.val.1 e.val.2 := by simp [encode]

omit [Fintype J] in
theorem graph_lt (T : Row s needs) {x y : Point s} (h : x.1 < y.1) :
    (graph T).Adj x y ↔ (⟨(x,y), h⟩ : Candidate s) ∈ T.val := by
  change (_ ∨ _ ∨ _) ↔ _
  constructor
  · rintro (eq | ⟨_, u⟩ | ⟨rev, _⟩)
    · exact False.elim (h.ne eq.1)
    · exact u
    · exact False.elim (h.not_gt rev)
  · exact fun u ↦ Or.inr (.inl ⟨h, u⟩)

theorem encode_graph (T : Row s needs) : encode (graph T) = T.val := by
  ext e
  rw [mem_encode]
  exact graph_lt T e.property

theorem graph_injective : Function.Injective (graph (s := s) (needs := needs)) := by
  intro T U h
  exact Subtype.ext ((encode_graph T).symm.trans ((congrArg encode h).trans (encode_graph U)))

theorem graph_encode (H : SimpleGraph (Point s))
    (clique : ∀ x y, x.1 = y.1 → x ≠ y → H.Adj x y)
    (ok : ∀ v, degreeAt s (encode H) v = needs v.1) :
    graph (s := s) (needs := needs) ⟨encode H, ok⟩ = H := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  change (_ ∨ _ ∨ _) ↔ _
  constructor
  · rintro (⟨h, ne⟩ | ⟨_, u⟩ | ⟨_, u⟩)
    · exact clique x y h ne
    · exact (mem_encode _ _).mp u
    · exact ((mem_encode _ _).mp u).symm
  · intro h
    rcases lt_trichotomy x.1 y.1 with xy | xy | xy
    · exact Or.inr (.inl ⟨xy, (mem_encode _ _).mpr h⟩)
    · exact Or.inl ⟨xy, h.ne⟩
    · exact Or.inr (.inr ⟨xy, (mem_encode _ _).mpr h.symm⟩)

theorem encode_degree (H : SimpleGraph (Point s)) (v : Point s) :
    degreeAt s (encode H) v = ((H.neighborFinset v).filter fun y ↦ y.1 ≠ v.1).card := by
  let N := (H.neighborFinset v).filter fun y ↦ y.1 ≠ v.1
  have mem (y) : y ∈ N ↔ H.Adj v y ∧ y.1 ≠ v.1 := by simp [N]
  unfold degreeAt
  rw [← card_filter_add_card_filter_not (s := N) (fun y ↦ v.1 < y.1)]
  congr 1
  · apply card_bij (fun e _ ↦ e.val.2)
    · intro e he
      obtain ⟨adj, rfl⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem _).mpr ⟨(mem_encode _ _).mp adj, e.property.ne'⟩, e.property⟩
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq)
    · intro y hy
      obtain ⟨hn, lt⟩ := mem_filter.mp hy
      exact ⟨⟨(v,y), lt⟩, mem_filter.mpr ⟨(mem_encode _ _).mpr ((mem _).mp hn).1, rfl⟩, rfl⟩
  · apply card_bij (fun e _ ↦ e.val.1)
    · intro e he
      obtain ⟨adj, rfl⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem _).mpr ⟨((mem_encode _ _).mp adj).symm, e.property.ne⟩,
        e.property.not_gt⟩
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    · intro y hy
      obtain ⟨hn, nlt⟩ := mem_filter.mp hy
      obtain ⟨adj, ne⟩ := (mem _).mp hn
      exact ⟨⟨(y,v), lt_of_le_of_ne (not_lt.mp nlt) ne⟩,
        mem_filter.mpr ⟨(mem_encode _ _).mpr adj.symm, rfl⟩, rfl⟩

variable (s)

theorem standard_iff (inj : Function.Injective label) (H : SimpleGraph (Point s)) :
    Realizes H (Color s label) ↔
      (∀ x y, x ≠ y → x.1 = y.1 → H.Adj x y) ∧
      ∀ x, s x.1 + degreeAt s (encode H) x = label x.1 := by
  simp only [Realizes, Color, ne_eq, inj.eq_iff, encode_degree, size]

theorem to_row (inj : Function.Injective label) (H : SimpleGraph (Point s))
    (hc : P29.Cluster H) (he : ∀ x, H.degree x + 1 = label x.1) :
    ∃ T : Row s (fun i ↦ label i - s i), graph T = H := by
  have r := (realizes_iff H (Color s label)).mpr ⟨hc, funext fun x ↦ (he x).symm⟩
  obtain ⟨cl, ext⟩ := (standard_iff s label inj H).mp r
  have ok (x) : degreeAt s (encode H) x = label x.1 - s x.1 := by
    rw [← ext x, Nat.add_sub_cancel_left]
  exact ⟨⟨encode H, ok⟩, graph_encode H (fun x y eq ne ↦ cl x y ne eq) ok⟩

theorem realizes_row (inj : Function.Injective label) (le : ∀ i, s i ≤ label i)
    (T : Row s (fun i ↦ label i - s i)) : Realizes (graph T) (Color s label) := by
  refine (standard_iff s label inj _).mpr ⟨fun _ _ ne eq ↦ Or.inl ⟨eq, ne⟩, ?_⟩
  intro x
  rw [encode_graph, T.property x]
  exact Nat.add_sub_of_le (le _)

theorem of_row (inj : Function.Injective label) (le : ∀ i, s i ≤ label i)
    (T : Row s (fun i ↦ label i - s i)) :
    P29.Cluster (graph T) ∧ ∀ x, (graph T).degree x + 1 = label x.1 := by
  obtain ⟨hc, he⟩ := (realizes_iff _ _).mp (realizes_row s label inj le T)
  exact ⟨hc, fun x ↦ (congrFun he x).symm⟩

omit [Fintype J] in
theorem adj_smul (g : Gamma s) (T : Row s needs) (x y : Point s) :
    (graph (g • T)).Adj (rename s g x) (rename s g y) ↔ (graph T).Adj x y := by
  have ordered (u v : Point s) (h : u.1 < v.1) :
      (graph (g • T)).Adj (rename s g u) (rename s g v) ↔ (graph T).Adj u v := by
    rw [graph_lt (g • T) (show (rename s g u).1 < (rename s g v).1 from h), graph_lt T h]
    exact mem_smul s needs g T ⟨(u,v), h⟩
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact ordered x y h
  · constructor
    · intro a
      exact Or.inl ⟨h, fun e ↦ a.ne (congrArg _ e)⟩
    · intro a
      exact Or.inl ⟨h, fun e ↦ a.ne ((rename s g).injective e)⟩
  · exact ⟨fun a ↦ ((ordered y x h).mp a.symm).symm,
      fun a ↦ ((ordered y x h).mpr a.symm).symm⟩

theorem iso_iff (inj : Function.Injective label) (le : ∀ i, s i ≤ label i)
    (T U : Row s (fun i ↦ label i - s i)) :
    Nonempty (graph T ≃g graph U) ↔ ∃ g : Gamma s, g • T = U := by
  rw [iso_iff_perms s label inj _ _ (realizes_row s label inj le T) (realizes_row s label inj le U)]
  constructor
  · rintro ⟨g, adj⟩
    refine ⟨g, graph_injective ?_⟩
    apply SimpleGraph.ext
    funext x y
    obtain ⟨u, rfl⟩ := (rename s g).surjective x
    obtain ⟨v, rfl⟩ := (rename s g).surjective y
    exact propext ((adj_smul s g T u v).trans (adj u v).symm)
  · rintro ⟨g, rfl⟩
    exact ⟨g, adj_smul s g T⟩

end
end P29.Standard
