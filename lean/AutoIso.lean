import Three

/-! # Executable isomorphism on Fin n, with no fixed vertices -/

namespace P29.Three

open SimpleGraph Finset

def rotation (k : ℕ) : Part :=
  if k % 3 = 0 then .a else if k % 3 = 1 then .b else .z

@[simp] theorem rotation_free (k : ℕ) : rotation k ≠ .fixed := by
  unfold rotation
  split_ifs <;> decide

variable {n : ℕ}

def split3 (v : Fin n) := rotation v.val

def emptyMap (n : ℕ) : Row (X := Fin n) (Y := Fin n) split3 .fixed := fun x ↦ x.val

/-- Full Boolean decision procedure. The only computational input besides the graphs
is the ability to decide adjacency, needed even for reading the graphs. -/
def autoSearch (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] :=
  search G H (degreeColor G) (degreeColor H) (fun _ _ ↦ False) (emptyMap n)

theorem autoSearch_iff (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    autoSearch G H = true ↔ Nonempty (G ≃g H) := by
  unfold autoSearch
  rw [search_correct, degree_iff]
  exact fun x _ _ ↦ False.elim (rotation_free _ x.property)

section Bits

variable {α : Type*} [DecidableEq α]

/-- Bits use the same ordered list of third-row indices on both sides of an intersection. -/
def pack (A : Finset α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x ∈ A then 1 else 0) ||| (pack A xs <<< 1)

theorem bit_pack (A : Finset α) (xs : List α) (i : ℕ) :
    (pack A xs).testBit i = true ↔ ∃ x, xs[i]? = some x ∧ x ∈ A := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    cases i with
    | zero => by_cases hx : x ∈ A <;> simp [pack, hx]
    | succ i =>
      have one : (1 : ℕ).testBit (i + 1) = false := by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i + 1))
      by_cases hx : x ∈ A <;> simp [pack, hx, Nat.testBit_or, Nat.testBit_shiftLeft, one, ih]

theorem and_nonzero (a b : ℕ) :
    a &&& b ≠ 0 ↔ ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : ¬(a.testBit i = true ∧ b.testBit i = true) := fun p ↦ hn ⟨i, p⟩
    simp only [Nat.testBit_and]
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro ⟨i, ha, hb⟩ hz
    have h := congrArg (fun v : ℕ ↦ v.testBit i) hz
    simp [Nat.testBit_and, ha, hb] at h

theorem pack_inter (A B : Finset α) (xs : List α) (covers : ∀ x ∈ A, x ∈ xs) :
    pack A xs &&& pack B xs ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [and_nonzero]
  simp only [bit_pack]
  constructor
  · rintro ⟨i, ⟨x, hx, ax⟩, ⟨y, hy, by'⟩⟩
    have eq := Option.some.inj (hx.symm.trans hy)
    subst y
    exact ⟨x, mem_inter.mpr ⟨ax, by'⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, b⟩ := mem_inter.mp hx
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (covers x a)
    have atx := List.getElem?_eq_some_iff.mpr ⟨hi, eq⟩
    exact ⟨i, ⟨x, atx, a⟩, x, atx, b⟩

end Bits

end P29.Three
