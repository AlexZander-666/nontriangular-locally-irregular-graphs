import Three

/-! # Termination of simultaneous color refinement, with a common palette -/

namespace P29.Three

open Finset
open scoped Classical
noncomputable section

universe u

variable {X Y : Type*} {C : Type u} [Fintype X] [Fintype Y]
  (G : SimpleGraph X) (H : SimpleGraph Y) (c : X → C) (d : Y → C)

def Stage (C : Type u) : ℕ → Type u
  | 0 => C
  | n + 1 => Stage C n × (Stage C n → ℕ)

def iterate : (n : ℕ) → X → Stage C n
  | 0 => c
  | n + 1 => refineColor G (iterate n)

def joint (n : ℕ) : X ⊕ Y → Stage C n := Sum.elim (iterate G c n) (iterate H d n)

def forget (n : ℕ) (z : Stage C (n + 1)) : Stage C n := z.1

theorem forget_joint (n : ℕ) (x : X ⊕ Y) :
    forget n (joint G H c d (n + 1) x) = joint G H c d n x := by
  cases x <;> rfl

def palette (n : ℕ) : Finset (Stage C n) := univ.image (joint G H c d n)

def Stable (n : ℕ) : Prop :=
  ∀ x y, joint G H c d n x = joint G H c d n y ↔
    joint G H c d (n + 1) x = joint G H c d (n + 1) y

theorem project_palette (n : ℕ) :
    (palette G H c d (n + 1)).image (forget n) = palette G H c d n := by
  rw [palette, image_image]
  exact congrArg (fun f ↦ univ.image f) (funext (forget_joint G H c d n))

theorem strict_growth (n : ℕ) (unstable : ¬Stable G H c d n) :
    (palette G H c d n).card < (palette G H c d (n + 1)).card := by
  rw [← project_palette]
  refine lt_of_le_of_ne card_image_le (fun eq ↦ unstable ?_)
  have inj := card_image_iff.mp eq
  have mem (x) : joint G H c d (n + 1) x ∈ palette G H c d (n + 1) :=
    mem_image_of_mem _ (mem_univ x)
  intro x y
  rw [← forget_joint G H c d n x, ← forget_joint G H c d n y]
  exact ⟨fun h ↦ inj (mem x) (mem y) h, congrArg (forget n)⟩

theorem finite_stop :
    ∃ n ≤ Fintype.card X + Fintype.card Y, Stable G H c d n := by
  let m := Fintype.card X + Fintype.card Y
  by_contra bad
  have growth (n) (hn : n ≤ m + 1) : n ≤ (palette G H c d n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have ne : ¬Stable G H c d n := fun eq ↦ bad ⟨n, Nat.le_of_succ_le_succ hn, eq⟩
      exact lt_of_le_of_lt (ih (by omega)) (strict_growth G H c d n ne)
  have upper : (palette G H c d (m + 1)).card ≤ m := by
    apply le_trans card_image_le
    rw [card_univ, Fintype.card_sum]
  exact Nat.not_succ_le_self m ((growth _ le_rfl).trans upper)

theorem iterate_iff (pin : X → Y → Prop) (n : ℕ) :
    Witness G H (iterate G c n) (iterate H d n) pin ↔ Witness G H c d pin := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (refine_iff G H (iterate G c n) (iterate H d n) pin).trans ih

theorem stop_iff (pin : X → Y → Prop) :
    ∃ n ≤ Fintype.card X + Fintype.card Y, Stable G H c d n ∧
      (Witness G H (iterate G c n) (iterate H d n) pin ↔ Witness G H c d pin) := by
  obtain ⟨n, hn, st⟩ := finite_stop G H c d
  exact ⟨n, hn, st, iterate_iff G H c d pin n⟩

end
end P29.Three
