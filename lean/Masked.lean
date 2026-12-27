import AutoIso
import Mathlib.Data.Finset.Sort

/-! # Precomputed bit masks for the two tables on Fin n -/

namespace P29.Three
open Finset SimpleGraph

section Order
variable {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]

def rowKey (r : α → β) := (univ.sort (α := α) (· ≤ ·)).map r

omit [LinearOrder β] in
theorem rowKey_injective : Function.Injective (rowKey (α := α) (β := β)) := by
  intro f g h
  funext x
  exact (List.map_inj_left.mp h) x (by simp)

def pre (f g : α → β) := rowKey f ≤ rowKey g
instance decPre : DecidableRel (pre (α := α) (β := β)) :=
  fun f g ↦ inferInstanceAs (Decidable (rowKey f ≤ rowKey g))
instance transPre : IsTrans _ (pre (α := α) (β := β)) :=
  ⟨fun _ _ _ h k ↦ le_trans h k⟩
instance antiPre : Std.Antisymm (pre (α := α) (β := β)) :=
  ⟨fun _ _ h k ↦ rowKey_injective (le_antisymm h k)⟩
instance totalPre : Std.Total (pre (α := α) (β := β)) := ⟨fun x y ↦ le_total (rowKey x) (rowKey y)⟩

def sortedRows (s : Finset (α → β)) := s.sort pre

theorem mem_sortedRows (s : Finset (α → β)) (r : α → β) : r ∈ sortedRows s ↔ r ∈ s := by
  unfold sortedRows
  exact mem_sort pre

end Order

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

abbrev Third (n : ℕ) := Row (X := Fin n) (Y := Fin n) split3 .z

def masks (zs : Finset (Third n)) (xs : List (Third n)) (i : Part) :=
  (catalog G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) (emptyMap n) zs i).image
    (fun a ↦ (a.1, pack a.2 xs))

def bitSearch : Bool :=
  let zs := rows G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) (emptyMap n) .z
  let xs := sortedRows zs
  let as := masks G H zs xs .a
  let bs := masks G H zs xs .b
  decide (Fintype.card (Fin n) = Fintype.card (Fin n) ∧
    Good G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) (emptyMap n) ∧
    ∃ a ∈ as, ∃ b ∈ bs, Agree G H a.1 b.1 ∧ a.2 &&& b.2 ≠ 0)

theorem pack_filtered (zs : Finset (Third n)) (p q : Third n → Prop)
    [DecidablePred p] [DecidablePred q] :
    pack (zs.filter p) (sortedRows zs) &&& pack (zs.filter q) (sortedRows zs) ≠ 0 ↔
      (zs.filter p ∩ zs.filter q).Nonempty :=
  pack_inter _ _ _ (fun _ hr ↦ (mem_sortedRows _ _).mpr (mem_filter.mp hr).1)

theorem bitSearch_auto :
    bitSearch G H = true ↔ autoSearch G H = true := by
  unfold bitSearch autoSearch search
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [masks, catalog, exists_mem_image, pack_filtered]

theorem bitSearch_iff :
    bitSearch G H = true ↔ Nonempty (G ≃g H) :=
  (bitSearch_auto G H).trans (autoSearch_iff G H)

section AllGraphs

open scoped Classical

/-- Logical statement with only the two graphs as inputs. For evaluation, supply
the concrete adjacency decision procedures to autoSearch and bitSearch. -/
theorem all_graphs (A B : SimpleGraph (Fin n)) :
    (autoSearch A B = true ↔ Nonempty (A ≃g B)) ∧
    (bitSearch A B = true ↔ Nonempty (A ≃g B)) :=
  ⟨autoSearch_iff A B, bitSearch_iff A B⟩

end AllGraphs
end P29.Three
