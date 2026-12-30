import Ready

/-! Converse directions for the two balance tests in Appendix A. -/
open Finset

namespace P29.Balance

variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V]

/-- Count each unordered pair once. Neither capacities nor positive rows are needed. -/
theorem half_of_rows {e : I → I → ℕ} {b : I → ℕ}
    (sym : ∀ i j, e i j = e j i) (diag : ∀ i, e i i = 0)
    (row : ∀ i, ∑ j, e i j = b i) :
    ∃ m : ℕ, ∑ i, b i = 2*m ∧ ∀ i, b i ≤ m :=
  let f := fun i j => if i < j then e i j else 0
  have split (i j) : e i j = f i j + f j i :=
    (lt_trichotomy i j).elim (fun h => by simp [f, h, h.not_gt])
      (fun rest => rest.elim (fun h => by simp [f, h, diag])
        (fun h => by simp [f, h, h.not_gt, sym i j]))
  have total : ∑ i, b i = 2 * ∑ i, ∑ j, f i j :=
    calc
      _ = ∑ i, ∑ j, (f i j + f j i) :=
        sum_congr rfl fun i _ => (row i).symm.trans (sum_congr rfl fun j _ => split i j)
      _ = _ := by simp only [sum_add_distrib, sum_comm (f := fun i j => f j i), two_mul]
  have lim (i j) : e i j + (if j = i then b i else 0) ≤ b j :=
    if h : j = i then by simp [h, diag]
    else by simpa only [if_neg h, add_zero, sym i j, row] using
      (single_le_sum (f := e j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have bd (i) : b i + b i ≤ 2 * ∑ k, ∑ j, f k j := by
    simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, row, total] using
      (sum_le_sum (s := univ) fun j _ => lim i j)
  ⟨_, total, fun i => by linarith only [bd i]⟩

/-- Appendix A, lines 585 and 596. Includes empty fibres and arbitrary zero demands. -/
theorem quotas_iff_half (c : V → I) (d b : I → ℕ)
    (amount : ∀ i, b i = (fiber c i).card * d i)
    (cap : ∀ i j, i ≠ j → min (b i) (b j) ≤ (fiber c i).card * (fiber c j).card) :
    (∃ e, Quotas c e d) ↔ ∃ m : ℕ, ∑ i, b i = 2*m ∧ ∀ i, b i ≤ m :=
  ⟨fun ⟨_, q⟩ => half_of_rows q.sym q.diag (fun i => (q.total i).trans (amount i).symm),
   fun ⟨m, total, bd⟩ => quota_allocation c d m b amount total bd cap⟩

end P29.Balance

namespace P29.Build
open P29.Extremal
open scoped Classical

variable {h t n : ℕ} {u : Vec}

/-- The total before assuming any balance condition. The weight bound prevents
a nonzero coordinate outside the low range. -/
theorem amount_of_size (t : ℕ) (size : Q u ≤ (h : ℤ) - 1) :
    (∑ i : Fin (h+1), b h t u i) = 2*A h t u + F h t u :=
  have hs : u.support ⊆ range h := fun i hi =>
    have hp : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hz := Q_at u i
    mem_range.mpr (by
      nlinarith [mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ (u i : ℤ) - 1 by omega)])
  have low : (∑ i ∈ range h, L h i (u i)) = u.sum (L h) :=
    (Finsupp.sum_of_support_subset u hs (L h) (fun i _ => by simp [L])).symm
  have hr : R h u = F h t u + A h t u - L h 0 (u 0) := by
    simpa only [A, X, sub_add_eq_sub_sub] using R_identity h t u
  have he : L h 0 (u 0) + R h u = u.sum (L h) :=
    Finsupp.add_sum_erase' u 0 (L h) (by simp [L])
  calc
    _ = u.sum (L h) + A h t u := by
      rw [Fin.sum_univ_eq_sum_range (b h t u), sum_range_succ, upper_b,
        sum_congr rfl (fun i hi => lower_b (t := t) (u := u) (mem_range.mp hi)), low]
    _ = _ := by linarith only [he, hr]

/-- Lines 624–628. The forward direction uses just the top and first low rows.
Only the reverse direction uses the dominance hypothesis via Ready. -/
theorem half_iff_bal (total : U u ≤ (h : ℤ) - t) (size : Q u ≤ (h : ℤ) - 1)
    (first : ∀ i, u i ≤ u 0) :
    (∃ m : ℤ, (∑ i : Fin (h+1), b h t u i) = 2*m ∧
      ∀ i : Fin (h+1), b h t u i ≤ m) ↔
    F h t u % 2 = 0 ∧ 0 ≤ F h t u ∧ F h t u ≤ 2 * R h u :=
  Iff.intro
    (fun ⟨m, sum, bd⟩ =>
      have hh : 0 < h := by linarith [U_nonneg u, U_le_Q u]
      have ha : A h t u ≤ m := upper_b.symm.trans_le (bd (Fin.last h))
      have hp : L h 0 (u 0) ≤ m :=
        (lower_b (t := t) (u := u) hh).symm.trans_le (bd ⟨0, by omega⟩)
      have ht := (amount_of_size t size).symm.trans sum
      have hr : R h u = F h t u + A h t u - L h 0 (u 0) := by
        simpa only [A, X, sub_add_eq_sub_sub] using R_identity h t u
      by omega)
    (fun ⟨even, lower, upper⟩ =>
      have r : Ready h t (Q u) u := ⟨rfl, total, size, first, even, lower, upper⟩
      have eq := amount r
      ⟨A h t u + F h t u / 2, by omega, fun i => by
        have := bound r i
        omega⟩)

open P29.Balance

/-- All class sizes are witnessed on Fin n, including empty classes. The extra
slot with label 0 is empty. Slot h has label h. -/
theorem quotas_iff_bal (hn : n = (∑ i ∈ range h, i) + t)
    (total : U u ≤ (h : ℤ) - t) (size : Q u ≤ (h : ℤ) - 1)
    (first : ∀ i, u i ≤ u 0) :
    (∃ c : Fin n → Fin (h+1), (∀ i, ((fiber c i).card : ℤ) = count h t u i) ∧
      ∃ e, Quotas c e (fun i => label h i - (fiber c i).card)) ↔
    F h t u % 2 = 0 ∧ 0 ≤ F h t u ∧ F h t u ≤ 2 * R h u :=
  let l := fun i : Fin (h+1) => label h i
  let a := fun (c : Fin n → Fin (h+1)) i => (fiber c i).card * (l i - (fiber c i).card)
  have cast (c : Fin n → Fin (h+1)) (card : ∀ i, ((fiber c i).card : ℤ) = count h t u i)
      (i : Fin (h+1)) : (a c i : ℤ) = b h t u i :=
    have le : (fiber c i).card ≤ l i :=
      Int.ofNat_le.mp ((card i).trans_le (by
        simp only [l, count, label, lo, X]
        split <;> omega))
    by simp only [a, Nat.cast_mul, Nat.cast_sub le, card, b, l]
  have sum (c : Fin n → Fin (h+1)) (card : ∀ i, ((fiber c i).card : ℤ) = count h t u i) :
      ((∑ i, a c i : ℕ) : ℤ) = ∑ i : Fin (h+1), b h t u i := by
    simp only [Nat.cast_sum, cast c card]
  Iff.intro
    (fun ⟨c, card, e, q⟩ =>
      (half_iff_bal total size first).mp
        (match half_of_rows (b := a c) q.sym q.diag q.total with
         | ⟨m, hm, bd⟩ =>
           ⟨m, by rw [← sum c card, hm, Nat.cast_mul, Nat.cast_ofNat],
            fun i => (cast c card i).symm.trans_le (Int.ofNat_le.mpr (bd i))⟩))
    (fun bal =>
      have r : Ready h t (Q u) u :=
        ⟨rfl, total, size, first, bal.1, bal.2.1, bal.2.2⟩
      let s := fun i : Fin (h+1) => (count h t u i).toNat
      have hs (i : Fin (h+1)) : (s i : ℤ) = count h t u i :=
        Int.toNat_of_nonneg (span r i).1
      have st : ∑ i, s i = n := Int.ofNat_inj.mp (by
        simp only [Nat.cast_sum, hs, range_sum r, hn, Nat.cast_add])
      match partition s st with
      | ⟨c, sc⟩ =>
        have card (i) : ((fiber c i).card : ℤ) = count h t u i := by rw [sc, hs]
        have cap (i j) (hne : i ≠ j) : min (a c i) (a c j) ≤ (fiber c i).card * (fiber c j).card :=
          Int.ofNat_le.mp (by
            rw [Nat.cast_min, cast c card, cast c card, Nat.cast_mul, card, card]
            rcases lt_or_gt_of_ne hne with hij|hji
            · exact cap_ordered r i j hij (by omega)
            · simpa only [min_comm, mul_comm] using cap_ordered r j i hji (by omega))
        ⟨c, card, (quotas_iff_half c _ (a c) (fun _ => rfl) cap).mpr
          (match (half_iff_bal total size first).mpr bal with
           | ⟨m, hm, bd⟩ =>
             have eq := (sum c card).trans hm
             ⟨m.toNat, by omega, fun i =>
               have le := (cast c card i).trans_le (bd i)
               by omega⟩)⟩)

end P29.Build
