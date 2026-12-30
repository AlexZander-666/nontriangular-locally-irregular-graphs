import Allocation
import Extremal
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.LinearCombination

/-! # Graph realization of the three nontrivial classes in Appendix A.3 -/

namespace P29.Balance

open Finset
open scoped Classical

/-- The final three class labels, followed by zero through h−2, including empty class 0. -/
abbrev Index (h : ℕ) := Option (Option (Option (Fin (h - 1))))

def triple (h : ℕ) (a b f : ℤ) : Index h → ℕ
  | none => f.toNat
  | some none => b.toNat
  | some (some none) => a.toNat
  | some (some (some i)) => i.val

def alloc (h : ℕ) (ab af bf : ℤ) : Index h → Index h → ℕ
  | none, some none | some none, none => bf.toNat
  | none, some (some none) | some (some none), none => af.toNat
  | some none, some (some none) | some (some none), some none => ab.toNat
  | _, _ => 0

theorem quota_nat {x y z u : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : z ≤ u) (eq : x + y = z * (u - z)) :
    x.toNat + y.toNat = z.toNat * (u.toNat - z.toNat) := by
  rw [← Int.toNat_add hx hy, eq, Int.toNat_mul hz (by omega)]
  congr 1
  omega

theorem cap_nat {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z ≤ x * y) :
    z.toNat ≤ x.toNat * y.toNat := by
  rw [← Int.toNat_mul hx hy]
  exact Int.toNat_le_toNat h

theorem split_range {R : Type*} [AddCommMonoid R] (h : ℕ) (hh : 3 ≤ h) (g : ℕ → R) :
    (∑ i ∈ range h, g i) = (∑ i ∈ range (h - 1), g i) + g (h - 1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ h by omega)] using sum_range_succ g (h - 1)

theorem three_case {n h t : ℕ} {q c w a b f ab af bf : ℤ}
    (hn : n = (∑ i ∈ range h, i) + t) (hh : 3 ≤ h)
    (args : P29.Extremal.Three h t q c w a b f ab af bf) :
    ∃ H : SimpleGraph (Fin n), P29.Cluster H ∧
      2 * (H.edgeFinset.card : ℤ) = P29.Extremal.base h t + q + c := by
  obtain ⟨ha, ua, hb, ub, hf, uf⟩ := args.sizes
  have hw := args.label
  have total := args.total
  let s := triple h a b f
  let label := triple h (h - 1 : ℤ) h (h + w : ℤ)
  let e := alloc h ab af bf
  have inj : Function.Injective label := by
    rintro (_ | _ | _ | i) (_ | _ | _ | j) eq <;> simp [label, triple] at * <;> omega
  let _ := LinearOrder.lift' label inj
  have le : ∀ i, s i ≤ label i := by
    rintro (_ | _ | _ | i) <;> simp [s, label, triple] <;> omega
  have sum : ∑ i, s i = n := by
    simp only [s, Fintype.sum_option, triple]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), hn, split_range h hh]
    omega
  have sym : ∀ i j, e i j = e j i := by
    rintro (_ | _ | _ | i) (_ | _ | _ | j) <;> rfl
  have diag : ∀ i, e i i = 0 := by
    rintro (_ | _ | _ | i) <;> rfl
  have left := quota_nat args.capAB.1 args.capAF.1 (by omega) ua args.left
  have mid := quota_nat args.capAB.1 args.capBF.1 (by omega) ub args.middle
  have right := quota_nat args.capAF.1 args.capBF.1 (by omega) uf args.right
  have row : ∀ i, ∑ j, e i j = s i * (label i - s i) := by
    rintro (_ | _ | _ | i) <;> simp [e, s, label, Fintype.sum_option, triple, alloc]
    · simpa [add_comm] using right
    · simpa [add_comm] using mid
    · simpa [add_comm] using left
  have cab := cap_nat (by omega : 0 ≤ a) (by omega : 0 ≤ b) args.capAB.2
  have caf := cap_nat (by omega : 0 ≤ a) (by omega : 0 ≤ f) args.capAF.2
  have cbf := cap_nat (by omega : 0 ≤ b) (by omega : 0 ≤ f) args.capBF.2
  have cap : ∀ i j, e i j ≤ s i * s j := by
    rintro (_ | _ | _ | i) (_ | _ | _ | j) <;> simp only [s, e, triple, alloc, Nat.zero_le] <;>
      first | assumption | rw [mul_comm]; assumption
  obtain ⟨H, cluster, edges⟩ := from_allocation s label inj le sum e sym diag row cap
  refine ⟨H, cluster, edges.trans ?_⟩
  simp only [s, label, Fintype.sum_option, triple, P29.Extremal.base, Int.toNat_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℤ) * (i - 1 : ℤ)), split_range h hh,
    Int.natCast_sub (by omega)]
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ a), Int.toNat_of_nonneg (by omega : 0 ≤ b),
    Int.toNat_of_nonneg (by omega : 0 ≤ f), Int.toNat_of_nonneg (by omega : 0 ≤ (h : ℤ) - 1),
    Int.toNat_of_nonneg (by omega : 0 ≤ (h : ℤ) + w)]
  norm_num
  linear_combination ((h : ℤ) - 1) * args.total + args.low + args.high

end P29.Balance
