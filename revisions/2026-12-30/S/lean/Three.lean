import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! # Three compatible rows of a colored graph isomorphism -/

namespace P29.Three

open SimpleGraph

variable {X Y C : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)
  (c : X → C) (d : Y → C) (pin : X → Y → Prop)

/-- A relation of required pairs. Conflicting specifications are allowed as input. -/
def Witness : Prop :=
  ∃ e : G ≃g H, (∀ x, d (e x) = c x) ∧ ∀ x y, pin x y → e x = y

inductive Part
  | fixed | a | b | z
  deriving DecidableEq

variable (p : X → Part)

/-- A row has no coordinates outside its own part. -/
abbrev Row (i : Part) := {x // p x = i} → Y

variable {p} {i j : Part}

/-- Same-part tests encode injectivity. Different-part tests exclude shared images. -/
def Agree (r : Row (Y := Y) p i) (s : Row (Y := Y) p j) : Prop :=
  ∀ x y, (r x = s y → x.val = y.val) ∧ (H.Adj (r x) (s y) ↔ G.Adj x.val y.val)

theorem agree_self (r : Row (Y := Y) p i) :
    Agree G H r r ↔ Function.Injective r ∧
      ∀ x y, H.Adj (r x) (r y) ↔ G.Adj x.val y.val :=
  ⟨fun h ↦ ⟨fun x y e ↦ Subtype.ext ((h x y).1 e), fun x y ↦ (h x y).2⟩,
   fun h x y ↦ ⟨fun e ↦ congrArg Subtype.val (h.1 e), h.2 x y⟩⟩

theorem agree_cross (h : i ≠ j) (r : Row (Y := Y) p i) (s : Row (Y := Y) p j) :
    Agree G H r s ↔ ∀ x y, r x ≠ s y ∧ (H.Adj (r x) (s y) ↔ G.Adj x.val y.val) := by
  constructor
  · intro u x y
    exact ⟨fun e ↦ h (x.property.symm.trans ((congrArg p ((u x y).1 e)).trans y.property)),
      (u x y).2⟩
  · exact fun u x y ↦ ⟨fun e ↦ False.elim ((u x y).1 e), (u x y).2⟩

theorem Agree.flip {G : SimpleGraph X} {H : SimpleGraph Y}
    {r : Row (Y := Y) p i} {s : Row (Y := Y) p j}
    (h : Agree G H r s) : Agree G H s r :=
  fun y x ↦ ⟨fun e ↦ ((h x y).1 e.symm).symm,
    ⟨fun a ↦ ((h x y).2.mp a.symm).symm, fun a ↦ ((h x y).2.mpr a.symm).symm⟩⟩

def Good (r : Row (Y := Y) p i) : Prop :=
  (∀ x, d (r x) = c x.val) ∧ (∀ x y, pin x.val y → r x = y) ∧ Agree G H r r

def Table (f : Row (Y := Y) p .fixed) (r : Row (Y := Y) p i) : Prop :=
  Good G H c d pin r ∧ Agree G H f r

/-- Third-table indices compatible with this row. -/
def Matches (f : Row (Y := Y) p .fixed) (r : Row (Y := Y) p i) :
    Set (Row (Y := Y) p .z) :=
  {z | Table G H c d pin f z ∧ Agree G H r z}

def Hit (f : Row (Y := Y) p .fixed) : Prop :=
  Good G H c d pin f ∧
  ∃ (a : Row (Y := Y) p .a) (b : Row (Y := Y) p .b),
    Table G H c d pin f a ∧ Table G H c d pin f b ∧ Agree G H a b ∧
    (Matches G H c d pin f a ∩ Matches G H c d pin f b).Nonempty

/-- A uniform interface for merging, including the already fixed points. -/
def Family (R : ∀ i, Row (Y := Y) p i) : Prop :=
  (∀ i, Good G H c d pin (R i)) ∧ ∀ i j, Agree G H (R i) (R j)

theorem hit_iff_family (f : Row (Y := Y) p .fixed) :
    Hit G H c d pin f ↔ ∃ R : ∀ i, Row (Y := Y) p i, R .fixed = f ∧ Family G H c d pin R := by
  constructor
  · rintro ⟨hf, a, b, ⟨ha, fa⟩, ⟨hb, fb⟩, ab, z, ⟨⟨hz, fz⟩, az⟩, _, bz⟩
    let R : ∀ i, Row (Y := Y) p i
      | .fixed => f
      | .a => a
      | .b => b
      | .z => z
    refine ⟨R, rfl, ?_, ?_⟩
    · intro k
      cases k
      · exact hf
      · exact ha
      · exact hb
      · exact hz
    · intro k l
      cases k <;> cases l
      · exact hf.2.2
      · exact fa
      · exact fb
      · exact fz
      · exact fa.flip
      · exact ha.2.2
      · exact ab
      · exact az
      · exact fb.flip
      · exact ab.flip
      · exact hb.2.2
      · exact bz
      · exact fz.flip
      · exact az.flip
      · exact bz.flip
      · exact hz.2.2
  · rintro ⟨R, rfl, h, e⟩
    exact ⟨h _, R .a, R .b, ⟨h _, e _ _⟩, ⟨h _, e _ _⟩, e _ _, R .z,
      ⟨⟨h _, e _ _⟩, e _ _⟩, ⟨h _, e _ _⟩, e _ _⟩

variable [Fintype X] [Fintype Y]

/-- The selected three rows and the supplied fixed map extend simultaneously. -/
theorem hit_iff (f : Row (Y := Y) p .fixed) :
    Fintype.card X = Fintype.card Y ∧ Hit G H c d pin f ↔
      ∃ e : G ≃g H, (∀ x, d (e x) = c x) ∧ (∀ x y, pin x y → e x = y) ∧
        ∀ x : {x // p x = .fixed}, e x.val = f x := by
  rw [hit_iff_family]
  constructor
  · rintro ⟨card, R, rfl, ok, cross⟩
    let g : X → Y := fun x ↦ R (p x) ⟨x, rfl⟩
    have inj : Function.Injective g :=
      fun x y h ↦ (cross (p x) (p y) ⟨x, rfl⟩ ⟨y, rfl⟩).1 h
    let E := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, card⟩)
    let e : G ≃g H := ⟨E, fun {x y} ↦ (cross (p x) (p y) ⟨x, rfl⟩ ⟨y, rfl⟩).2⟩
    refine ⟨e, fun x ↦ (ok (p x)).1 ⟨x, rfl⟩, fun x ↦ (ok (p x)).2.1 ⟨x, rfl⟩, ?_⟩
    have ext (k : Part) (x : {x // p x = k}) : e x.val = R k x := by
      obtain ⟨x, rfl⟩ := x
      rfl
    exact ext _
  · rintro ⟨e, col, req, ext⟩
    let R : ∀ i, Row (Y := Y) p i := fun _ x ↦ e x.val
    have cross : ∀ i j, Agree G H (R i) (R j) :=
      fun _ _ _ _ ↦ ⟨fun h ↦ e.injective h, e.map_adj_iff⟩
    exact ⟨Fintype.card_congr e.toEquiv, R, funext ext,
      fun i ↦ ⟨fun x ↦ col x.val, fun x ↦ req x.val, cross i i⟩, cross⟩

theorem witness_iff_hit (p : X → Part) :
    Witness G H c d pin ↔ Fintype.card X = Fintype.card Y ∧
      ∃ f : Row (Y := Y) p .fixed, Hit G H c d pin f := by
  constructor
  · rintro ⟨e, col, req⟩
    let f : Row (Y := Y) p .fixed := fun x ↦ e x.val
    obtain ⟨card, h⟩ := (hit_iff G H c d pin f).mpr ⟨e, col, req, fun _ ↦ rfl⟩
    exact ⟨card, f, h⟩
  · rintro ⟨card, f, h⟩
    obtain ⟨e, col, req, _⟩ := (hit_iff G H c d pin f).mp ⟨card, h⟩
    exact ⟨e, col, req⟩

/-- Singleton target colors force a specified fixed row. -/
theorem singleton_iff (f : Row (Y := Y) p .fixed)
    (uniq : ∀ x y, d y = c x.val → y = f x) :
    Witness G H c d pin ↔ Fintype.card X = Fintype.card Y ∧ Hit G H c d pin f := by
  rw [hit_iff]
  exact ⟨fun ⟨e, col, req⟩ ↦ ⟨e, col, req, fun x ↦ uniq x _ (col _)⟩,
    fun ⟨e, col, req, _⟩ ↦ ⟨e, col, req⟩⟩

omit [Fintype X] [Fintype Y] in
theorem pin_consistent (h : Witness G H c d pin) {x x' : X} {y y' : Y}
    (a : pin x y) (b : pin x' y') :
    d y = c x ∧ (x = x' ↔ y = y') ∧ (H.Adj y y' ↔ G.Adj x x') := by
  obtain ⟨e, col, req⟩ := h
  rw [← req x y a, ← req x' y' b]
  exact ⟨col x, e.injective.eq_iff.symm, e.map_adj_iff⟩

/-- Color histogram, with zero for empty classes. -/
noncomputable def count (P : X → Prop) : ℕ := by
  classical
  exact Fintype.card {x // P x}

theorem count_congr (e : X ≃ Y) (P : X → Prop) (Q : Y → Prop)
    (iff : ∀ x, P x ↔ Q (e x)) : count P = count Q := by
  classical
  exact Fintype.card_congr (e.subtypeEquiv iff)

noncomputable def sizes (c : X → C) (k : C) := count (fun x ↦ c x = k)

theorem same_sizes (h : Witness G H c d pin) : sizes c = sizes d := by
  obtain ⟨e, col, _⟩ := h
  funext k
  exact count_congr e.toEquiv _ _ fun x ↦ by change c x = k ↔ d (e x) = k; rw [col]

/-- Common encoding of old color and the entire multiset of neighbor colors. -/
noncomputable def refineColor (x : X) : C × (C → ℕ) :=
  (c x, fun k ↦ count (fun y ↦ G.Adj x y ∧ c y = k))

theorem refine_iff :
    Witness G H (refineColor G c) (refineColor H d) pin ↔ Witness G H c d pin := by
  constructor
  · rintro ⟨e, col, req⟩
    exact ⟨e, fun x ↦ congrArg Prod.fst (col x), req⟩
  · rintro ⟨e, col, req⟩
    refine ⟨e, fun x ↦ Prod.ext (col x) ?_, req⟩
    funext k
    symm
    refine count_congr e.toEquiv _ _ (fun y ↦ ?_)
    change G.Adj x y ∧ c y = k ↔ H.Adj (e x) (e y) ∧ d (e y) = k
    rw [e.map_adj_iff, col]

/-- Taking complements preserves the very same equivalence of vertices. -/
def complementIso (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change Hᶜ.Adj (e x) (e y) ↔ Gᶜ.Adj x y
    rw [compl_adj, compl_adj, e.map_adj_iff, ne_eq, ne_eq, e.injective.eq_iff]

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Class number in the deletion graph. -/
def degreeColor (x : X) := G.degree x + 1

theorem degree_iff :
    Witness G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) ↔ Nonempty (G ≃g H) := by
  constructor
  · exact fun ⟨e, _⟩ ↦ ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨e, fun x ↦ congrArg Nat.succ (e.degree_eq x), fun _ _ h ↦ h.elim⟩

/-- Here G and H are the two deletion graphs. The left side is ordinary graph isomorphism. -/
theorem original_iff (p : X → Part) :
    Nonempty (Gᶜ ≃g Hᶜ) ↔
      sizes (degreeColor G) = sizes (degreeColor H) ∧ Fintype.card X = Fintype.card Y ∧
      ∃ f : Row (Y := Y) p .fixed,
        Hit G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) f := by
  rw [← witness_iff_hit]
  constructor
  · intro h
    have w := (degree_iff G H).mpr (by
      obtain ⟨e⟩ := h
      simpa only [compl_compl] using (show Nonempty (Gᶜᶜ ≃g Hᶜᶜ) from ⟨complementIso _ _ e⟩))
    exact ⟨same_sizes _ _ _ _ _ w, w⟩
  · rintro ⟨_, e, _⟩
    exact ⟨complementIso _ _ e⟩

section Search

variable [DecidableEq X] [DecidableEq Y] [DecidableEq C] [DecidableRel pin]

instance decAgree (r : Row (Y := Y) p i) (s : Row (Y := Y) p j) :
    Decidable (Agree G H r s) := by
  unfold Agree
  infer_instance

instance decGood (r : Row (Y := Y) p i) : Decidable (Good G H c d pin r) := by
  unfold Good
  infer_instance

instance decTable (f : Row (Y := Y) p .fixed) (r : Row (Y := Y) p i) :
    Decidable (Table G H c d pin f r) := by
  unfold Table
  infer_instance

/-- Enumerate only same-color choices in a single part, then apply all row tests. -/
def rows (f : Row (Y := Y) p .fixed) (i : Part) : Finset (Row (Y := Y) p i) :=
  (Fintype.piFinset (fun x : {x // p x = i} ↦
    Finset.univ.filter (fun y ↦ d y = c x.val))).filter (Table G H c d pin f)

theorem mem_rows (f : Row (Y := Y) p .fixed) (r : Row (Y := Y) p i) :
    r ∈ rows G H c d pin f i ↔ Table G H c d pin f r := by
  rw [rows, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨And.right, fun h ↦ ⟨fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.1 x⟩, h⟩⟩

/-- Materialize the set of compatible third rows for each row of table one or two. -/
def catalog (f : Row (Y := Y) p .fixed) (zs : Finset (Row (Y := Y) p .z))
    (i : Part) : Finset (Row (Y := Y) p i × Finset (Row (Y := Y) p .z)) :=
  (rows G H c d pin f i).image (fun a ↦ (a, zs.filter (Agree G H a)))

/-- Evaluate two precomputed tables by pair checks and a nonempty intersection. -/
def search (f : Row (Y := Y) p .fixed) : Bool :=
  let zs := rows G H c d pin f .z
  let as := catalog G H c d pin f zs .a
  let bs := catalog G H c d pin f zs .b
  decide (Fintype.card X = Fintype.card Y ∧ Good G H c d pin f ∧
    ∃ a ∈ as, ∃ b ∈ bs, Agree G H a.1 b.1 ∧ (a.2 ∩ b.2).Nonempty)

theorem search_iff (f : Row (Y := Y) p .fixed) :
    search G H c d pin f = true ↔ Fintype.card X = Fintype.card Y ∧ Hit G H c d pin f := by
  unfold search
  rw [decide_eq_true_eq]
  simp only [catalog, Finset.exists_mem_image, mem_rows,
    Finset.Nonempty, Finset.mem_inter, Finset.mem_filter, Hit, Set.Nonempty, Set.mem_inter_iff,
    Matches, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨card, good, a, ha, b, hb, ab, m⟩
    exact ⟨card, good, a, b, ha, hb, ab, m⟩
  · rintro ⟨card, good, a, b, ha, hb, ab, m⟩
    exact ⟨card, good, a, ha, b, hb, ab, m⟩

theorem search_correct (f : Row (Y := Y) p .fixed)
    (uniq : ∀ x y, d y = c x.val → y = f x) :
    search G H c d pin f = true ↔ Witness G H c d pin := by
  rw [search_iff, singleton_iff G H c d pin f uniq]

end Search
end P29.Three
