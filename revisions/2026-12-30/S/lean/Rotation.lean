import AutoIso
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Round-robin splitting with the phase continued across color classes -/

namespace P29.Three

open Finset

def load (p : Part) (start len : ℕ) :=
  ∑ i ∈ range len, if rotation (start + i) = p then 1 else 0

def residue : Part → ℕ
  | .a => 0
  | .b => 1
  | .z => 2
  | .fixed => 3

theorem pulse (n : ℕ) :
    n / 3 + (if n % 3 = 2 then 1 else 0) = (n + 1) / 3 := by
  split <;> omega

theorem pulse_iff (p : Part) (h : p ≠ .fixed) (k : ℕ) :
    rotation k = p ↔ (k + (5 - residue p)) % 3 = 2 := by
  rw [Nat.add_mod]
  have rem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases rem with r | r | r <;> cases p <;> simp [rotation, residue, r] at *

theorem load_formula (p : Part) (h : p ≠ .fixed) (start len : ℕ) :
    load p start len = (len + (start + 5 - residue p) % 3) / 3 := by
  induction len with
  | zero => simp [load]
  | succ len ih =>
    unfold load at *
    rw [sum_range_succ, ih]
    have e : rotation (start + len) = p ↔
        (len + (start + 5 - residue p) % 3) % 3 = 2 := by
      rw [Nat.add_mod_mod]
      rw [pulse_iff p h]
      have hr : residue p ≤ 5 := by cases p <;> decide
      rw [show start + len + (5 - residue p) = len + (start + 5 - residue p) by omega]
    rw [if_congr e rfl rfl, pulse, Nat.add_right_comm len]

theorem load_bound (p : Part) (h : p ≠ .fixed) (start len : ℕ) :
    len / 3 ≤ load p start len ∧ load p start len ≤ (len + 2) / 3 := by
  rw [load_formula p h]
  omega

theorem load_add (p : Part) (start len more : ℕ) :
    load p start (len + more) = load p start len + load p (start + len) more := by
  simp only [load, sum_range_add, Nat.add_assoc]

/-- Class lengths come in the order of traversal. The next class starts at the
previous ending phase, including when the previous class was empty. -/
def colorLoad (p : Part) (start : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => load p start n + colorLoad p (start + n) ns

theorem continuous (p : Part) (start : ℕ) (ns : List ℕ) :
    colorLoad p start ns = load p start ns.sum := by
  induction ns generalizing start with
  | nil => simp [colorLoad, load]
  | cons n ns ih => rw [colorLoad, ih, List.sum_cons, load_add]

theorem continuous_bound (p : Part) (h : p ≠ .fixed) (start : ℕ) (ns : List ℕ) :
    ns.sum / 3 ≤ colorLoad p start ns ∧ colorLoad p start ns ≤ (ns.sum + 2) / 3 := by
  rw [continuous]
  exact load_bound p h _ _

theorem split_card (n : ℕ) (p : Part) :
    Fintype.card {x : Fin n // split3 x = p} = load p 0 n := by
  rw [Fintype.card_subtype, card_filter]
  unfold load
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if rotation (0 + i) = p then (1 : ℕ) else 0)]
  refine sum_congr rfl (fun x _ ↦ ?_)
  by_cases h : rotation x.val = p <;> simp [split3, h]

theorem split_bound (n : ℕ) (p : Part) (h : p ≠ .fixed) :
    n / 3 ≤ Fintype.card {x : Fin n // split3 x = p} ∧
      Fintype.card {x : Fin n // split3 x = p} ≤ (n + 2) / 3 := by
  rw [split_card]
  exact load_bound p h _ _

end P29.Three
