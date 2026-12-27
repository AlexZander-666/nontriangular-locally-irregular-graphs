import Extremal
import Allocation
import Cut
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
open Finset
open P29.Extremal
namespace P29.Build
noncomputable section
variable {h t : ℕ} {q : ℤ} {u : Vec}

def X (t : ℕ) (u : Vec) : ℤ := t + U u
def A (h t : ℕ) (u : Vec) : ℤ := X t u * (h - X t u)
def lo (h : ℕ) (u : Vec) (i : ℕ) : ℤ := (h : ℤ) - 1 - i - u i
def label (h i : ℕ) : ℕ := if i < h then h-1-i else h
def count (h t : ℕ) (u : Vec) (i : ℕ) : ℤ := if i < h then lo h u i else X t u
def b (h t : ℕ) (u : Vec) (i : ℕ) : ℤ := count h t u i * (label h i - count h t u i)

theorem x_bounds (r : Ready h t q u) : (0 : ℤ) ≤ X t u ∧ X t u ≤ h := by
  have := U_nonneg u
  have := r.total
  unfold X; omega

theorem lo_pos (r : Ready h t q u) {i : ℕ} (hi : i < h) : 0 ≤ lo h u i := by
  have hb := r.size
  have hi' := Q_at u i
  unfold lo
  by_cases hz : u i = 0
  · omega
  · nlinarith [mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ (u i : ℤ)-1 by omega)]

theorem span (r : Ready h t q u) (i : ℕ) : 0 ≤ count h t u i ∧ count h t u i ≤ label h i := by
  unfold count label
  split
  · rename_i hi
    exact ⟨lo_pos r hi,by unfold lo;omega⟩
  · exact x_bounds r

theorem inj (h : ℕ) : Function.Injective (fun i : Fin (h+1) => label h i) := by
  intro i j eq
  apply Fin.ext
  simp only [label] at eq
  split_ifs at eq <;> omega

theorem lower_b {i : ℕ} (hi : i < h) : b h t u i = L h i (u i) := by
  simp only [b,count,label,if_pos hi,lo,L]
  rw [show (↑(h-1-i) : ℤ) = (h : ℤ)-1-i by omega]
  ring

theorem upper_b : b h t u h = A h t u := by simp [b,label,count,A]

theorem sums (r : Ready h t q u) (f : ℕ → ℕ → ℤ) (hf : ∀ i, f i 0 = 0) :
    (∑ i ∈ range h, f i (u i)) = u.sum f := by
  have hs : u.support ⊆ range h := by
    intro i hi
    have hp := Finsupp.mem_support_iff.mp hi
    have hq := Q_at u i
    have ht := r.size
    rw [mem_range]
    nlinarith [mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ (u i : ℤ)-1 by omega)]
  exact (sum_subset hs fun i _ hn => by rw [Finsupp.notMem_support_iff.mp hn,hf]).symm

theorem range_sum (r : Ready h t q u) :
    (∑ i : Fin (h+1), count h t u i) = (∑ i ∈ range h, (i : ℤ)) + t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => count h t u i),sum_range_succ]
  have hl : ∀ i ∈ range h, count h t u i = (↑(h-1-i) : ℤ) - u i :=
    fun i hi => by
      have := mem_range.mp hi
      rw [count,if_pos this,lo]
      omega
  rw [sum_congr rfl hl,sum_sub_distrib, sum_range_reflect (fun i => (i : ℤ)),
    sums r (fun _ n => (n : ℤ)) (by simp)]
  simp [count,X,U]

theorem volume (r : Ready h t q u) :
    (∑ i : Fin (h+1), count h t u i * ((label h i : ℤ)-1)) = P29.base h t + q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => count h t u i * ((label h i : ℤ)-1)),sum_range_succ]
  have hl : ∀ i ∈ range h, count h t u i * ((label h i : ℤ)-1) =
      (↑(h-1-i) : ℤ) * ((↑(h-1-i) : ℤ)-1) + ((i : ℤ)+1)*u i - ((h : ℤ)-1)*u i :=
    fun i hi => by
      have := mem_range.mp hi
      rw [count,label,if_pos this,if_pos this,lo, show (↑(h-1-i) : ℤ) = (h : ℤ)-1-i by omega]
      ring
  rw [sum_congr rfl hl,sum_sub_distrib,sum_add_distrib,
    sum_range_reflect (fun i => (i : ℤ)*(i- (1 : ℤ))),← mul_sum,
    sums r (fun k n => ((k : ℤ)+1)*n) (by simp),sums r (fun _ n => (n : ℤ)) (by simp)]
  simp only [count,label,lt_self_iff_false,if_false,P29.base,X,← r.weight,Q,U]
  ring

theorem amount (r : Ready h t q u) :
    (∑ i : Fin (h+1), b h t u i) = 2*A h t u + F h t u := by
  rw [Fin.sum_univ_eq_sum_range (b h t u),sum_range_succ,upper_b,
    sum_congr rfl (fun i hi => lower_b (t := t) (u := u) (mem_range.mp hi)),
    sums r (L h) (by simp [L])]
  have hr := R_identity h t u
  have he := Finsupp.add_sum_erase' u 0 (L h) (by simp [L])
  unfold R at hr
  unfold A X
  linarith only [he,hr]

theorem dom (r : Ready h t q u) {i : ℕ} (_hi : i < h) :
    L h i (u i) ≤ L h 0 (u 0) := by
  by_cases hz : i = 0
  · simp [hz]
  have h1 := r.first i
  have h2 := gap_at u i
  have h3 := U_at u 0
  have h4 := r.size
  have h5 : (u i : ℤ) ≤ (i : ℤ)*u i := by
    nlinarith [mul_nonneg (show 0 ≤ (i : ℤ)-1 by omega) (Int.natCast_nonneg (u i))]
  simp only [L,Nat.cast_zero]
  nlinarith [mul_nonneg (show 0 ≤ (u 0 : ℤ) - u i by omega)
    (show 0 ≤ (h : ℤ) - 1 - u 0 - u i by omega)]

theorem bound (r : Ready h t q u) (i : ℕ) :
    2 * b h t u i ≤ 2*A h t u + F h t u := by
  by_cases hi : i < h
  · rw [lower_b hi]
    have hr := R_identity h t u
    unfold A X
    linarith only [dom r hi,hr,r.upper]
  · simp only [b,count,label,if_neg hi,A]
    linarith only [r.lower]

theorem cap_ordered (r : Ready h t q u) (i j : ℕ) (hij : i < j) (hj : j ≤ h) :
    min (b h t u i) (b h t u j) ≤ count h t u i * count h t u j := by
  have hi : i < h := by omega
  by_cases hz : j < h ∧ u j = 0
  · have hn := mul_nonneg (span r i).1 (span r j).1
    exact (min_le_right _ _).trans (by simpa [lower_b hz.1,L,hz.2] using hn)
  refine (min_le_left _ _).trans ?_
  rw [lower_b hi, count,if_pos hi]
  have le : (u i : ℤ) ≤ count h t u j := by
    by_cases he : j < h
    · rw [count, if_pos he,lo]
      have hs := gap_at u j
      have hu := U_at u i
      have hq := r.size
      have nz : u j ≠ 0 := fun e => hz ⟨he,e⟩
      have hsum : (u i : ℤ) + u j ≤ U u := by
          unfold U
          rw [← Finsupp.add_sum_erase' u j _ (by simp)]
          have hb := U_at (u.erase j) i
          simpa [U,Finsupp.erase_apply,hij.ne,add_comm] using add_le_add_left hb (u j : ℤ)
      nlinarith [mul_nonneg (Int.natCast_nonneg j) (show 0 ≤ (u j : ℤ)-1 by omega)]
    · rw [count,if_neg he,X]
      have := U_at u i
      omega
  rw [L,show (h : ℤ) - ((i : ℤ)+1) - u i = lo h u i by unfold lo;ring,mul_comm]
  exact mul_le_mul_of_nonneg_left le (lo_pos r hi)

open scoped Classical

theorem realize (r : Ready h t q u) {n : ℕ} (hn : n = (∑ i ∈ range h, i) + t) :
    ∃ H : SimpleGraph (Fin n), Cluster H ∧
      2 * (H.edgeFinset.card : ℤ) = P29.base h t + q := by
  let s : Fin (h+1) → ℕ := fun i => (count h t u i).toNat
  let l : Fin (h+1) → ℕ := fun i => label h i
  let a := fun i => s i * (l i - s i)
  have hs (i : Fin (h+1)) : (s i : ℤ) = count h t u i := Int.toNat_of_nonneg (span r i).1
  have le (i : Fin (h+1)) : s i ≤ l i := Int.ofNat_le.mp ((hs i).trans_le (span r i).2)
  have ha (i : Fin (h+1)) : (a i : ℤ) = b h t u i := by
    unfold a b l
    rw [Nat.cast_mul,Nat.cast_sub (le i),hs]
  have st : ∑ i, s i = n := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum,hs,range_sum r,hn,Nat.cast_add]
  have bt : (((∑ i, a i) : ℕ) : ℤ) = 2*A h t u + F h t u := by
    rw [Nat.cast_sum]
    exact (sum_congr rfl fun i _ => ha i).trans (amount r)
  let m := (∑ i, a i) / 2
  have even := r.even
  have he : (∑ i, a i) = 2*m := by unfold m; omega
  have bd (i : Fin (h+1)) : a i ≤ m := by
    have := bound r i
    rw [← ha i] at this
    omega
  have cap (i j : Fin (h+1)) (hne : i ≠ j) : min (a i) (a j) ≤ s i * s j := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_min,ha i,ha j,Nat.cast_mul,hs,hs]
    rcases lt_or_gt_of_ne hne with hi|hi
    · exact cap_ordered r i j hi (by omega)
    · rw [min_comm,mul_comm]
      exact cap_ordered r j i hi (by omega)
  obtain ⟨H,c,eq⟩ := Balance.from_half s l (inj h) le st m he bd cap
  refine ⟨H,c,eq.trans ?_⟩
  simp only [hs,l]
  exact volume r

end
end P29.Build
