import Scan
import Upper

/-! Class-count and budget consequences, with the same shift h = n+2 as Bridge. -/
namespace P29.Width

open Finset Irregular29 SimpleGraph

def active (s : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun i ↦ 0 < s i ∧ s i < (i : ℤ)

theorem span {s : ℕ → ℤ} {n N : ℕ} {v : ℤ}
    (hv : v = 0 ∨ v = 1 ∨ v = 2)
    (hl : ∀ k, k < n → s (n-1-k) < (↑(n-1-k : ℕ) : ℤ) → (k : ℤ)+3+v ≤ 4)
    (ha : 0 < s (n+3) → 1 ≤ v)
    (hb : 0 < s (n+4) → 2 ≤ v)
    (hh : ∀ k, k < N → s (n+2+(k+3)) = 0) :
    active s N ⊆ Icc (n+2+v.toNat-4) (n+2+v.toNat) := by
  intro i hi
  obtain ⟨hi,hp,hs⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  rw [mem_Icc]
  constructor
  · by_cases he : i < n
    · have heq : n-1-(n-1-i) = i := by omega
      have hw := hl (n-1-i) (by omega) (by rw [heq]; exact hs)
      omega
    · omega
  · by_cases hbig : n+5 ≤ i
    · have he := hh (i-(n+5)) (by omega)
      rw [show n+2+(i-(n+5)+3) = i by omega] at he
      omega
    · by_cases e1 : i = n+3
      · subst i
        have := ha hp
        omega
      · by_cases e2 : i = n+4
        · subst i
          have := hb hp
          omega
        · omega

theorem five {s : ℕ → ℤ} {N a : ℕ} (hs : active s N ⊆ Icc (a-4) a) :
    (active s N).card ≤ 5 ∧ (∑ i ∈ active s N, s i) ≤ 5 * (a : ℤ) := by
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hf : (active s N).card ≤ 5 := by omega
  refine ⟨hf, ?_⟩
  have hx := sum_le_card_nsmul (active s N) s (a : ℤ) (by
    intro i hi
    have hu := (mem_Icc.mp (hs hi)).2
    have ht := (mem_filter.mp hi).2.2
    omega)
  rw [nsmul_eq_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg a))

variable {V : Type} [Fintype V] (G : SimpleGraph V)
open scoped Classical

theorem graph_span (n : ℕ) (hr : Restricted G n) :
    active (size G) (Fintype.card V) ⊆
      Icc (n+2+(excess G (n+2)).toNat-4) (n+2+(excess G (n+2)).toNat) := by
  have hw := hr.1.1
  unfold Rows at hw
  have hs := hr.2.1
  have hh := hr.1.2
  apply span
  · tauto
  · intro k hk hlt
    exact (hs k hk (by simp only [lowerVec, deficit]; omega)).1
  · change 0 < (upperVec G (n+2)).a → _
    omega
  · change 0 < (upperVec G (n+2)).b → _
    omega
  · exact hh

theorem full_prefix (n : ℕ) (hr : Restricted G n) (cl : Cluster G)
    (i : ℕ) (hi : i ≤ n+2-5) :
    size G i = (i : ℤ) := by
  by_cases hz : i = 0
  · subst i
    have hd := deficit_nonneg G cl 0
    have hs : 0 ≤ size G 0 := by simp [size]
    unfold deficit at hd
    omega
  have heq : n-1-(n-1-i) = i := by omega
  have hd := deficit_nonneg G cl i
  have hv := excess_nonneg G (n+2)
  unfold deficit at hd
  by_contra he
  have hp : 0 < (lowerVec G n).u (n-1-i) := by
    simp only [lowerVec, deficit, heq]
    omega
  have hh := (hr.2.1 _ (by omega) hp).1
  omega

theorem graph_five (n : ℕ) (t : ℤ) (ht : 1 ≤ t) (cl : Cluster G)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t)
    (he : (G.edgeFinset.card : ℤ) = Scalar.I (↑(n+2 : ℕ)) t (base (n+2) t)) :
    (active (size G) (Fintype.card V)).card ≤ 5 ∧
    (∑ i ∈ active (size G) (Fintype.card V), size G i) ≤ 5 * ((n : ℤ)+4) ∧
    ∀ i : ℕ, i ≤ n+2-5 → size G i = (i : ℤ) := by
  have hr := all_equalities G n t ht cl hn he
  have hf := five (graph_span G n hr)
  have hw := hr.1.1
  unfold Rows at hw
  exact ⟨hf.1, hf.2.trans (by omega), full_prefix G n hr cl⟩

theorem graph_budget (n : ℕ) (t : ℤ) (ht : 1 ≤ t) (hd : t < ↑(n+2 : ℕ)) (cl : Cluster G)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t)
    (he : (G.edgeFinset.card : ℤ) = Scalar.I (↑(n+2 : ℕ)) t (base (n+2) t)) :
    let h := n+2
    let q := loss G h
    let v := excess G h
    let B := base h t
    q + v = Scan.first h t + Scalar.slack h t B ∧
    0 ≤ Scalar.slack h t B ∧ Scalar.slack h t B ≤ 2 ∧
    (v = 0 ∨ v = 1 ∨ v = 2) ∧ q ≤ (h : ℤ)-t+2 ∧
    (v = 2 → q = Scan.first h t ∧ Scalar.Exceptional h t B) := by
  have hq := Scalar.minimal (parameter G n t cl hn)
  rw [← weighted] at hq
  have hb := budget G (n+2) t hn
  rw [he] at hb
  exact Scan.row_budget ht hd hq (excess_nonneg G _) hb

theorem mass_bound (n : ℕ) (hr : Restricted G n) (cl : Cluster G) :
    (∑ i ∈ active (size G) (Fintype.card V), size G i) ≤
    (Fintype.card V : ℤ) - ∑ i ∈ range (n+2-5+1), (i : ℤ) := by
  let J := active (size G) (Fintype.card V)
  let P := range (n+2-5+1)
  have hp : ∀ i ∈ P, size G i = (i : ℤ) :=
    fun i hi ↦ full_prefix G n hr cl i (by have := mem_range.mp hi; omega)
  have disj : Disjoint J P := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (mem_filter.mp hi).2.2.ne (hp i hi')
  rw [le_sub_iff_add_le, ← sum_congr (s₁ := P) rfl hp, ← sum_union disj]
  change (∑ i ∈ J ∪ P, ((fibre G i).card : ℤ)) ≤ _
  rw [← Nat.cast_sum]
  have hh := sum_card_fiberwise_eq_card_filter (univ : Finset V) (J ∪ P)
    (fun x ↦ G.degree x + 1)
  unfold fibre
  rw [hh]
  exact Int.ofNat_le.mpr (card_le_univ _)

end P29.Width
