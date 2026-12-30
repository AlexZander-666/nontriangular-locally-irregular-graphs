import Graph
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace P29
variable {V : Type} [Fintype V] (H : SimpleGraph V)
local instance (priority := 2000) useDec (G : SimpleGraph V) : DecidableRel G.Adj := decAdj G

def low (h : ℕ) := univ.filter fun x => H.degree x + 1 < h
def high (h : ℕ) := univ.filter fun x => ¬H.degree x + 1 < h
def block (A : Finset V) (x : V) := A.filter fun y => H.Adj x y

omit [Fintype V] in
theorem cross_swap (A B : Finset V) :
    ∑ x ∈ A, (block H B x).card = ∑ x ∈ B, (block H A x).card :=
  calc
  _ = ∑ x ∈ A, ∑ y ∈ B, if H.Adj x y then 1 else 0 :=
    sum_congr rfl fun x _ => by rw [block, card_eq_sum_ones, sum_filter]
  _ = _ := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp only [block, card_eq_sum_ones, sum_filter, H.adj_comm x]

theorem upper_each (h : ℕ) (x : V) (hx : x ∈ high H h) :
    H.degree x + 1 ≤ (high H h).card + (block H (low H h) x).card := by
  have hb : block H (high H h) x ⊆ (high H h).erase x :=
    fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  have split : (block H (low H h) x).card + (block H (high H h) x).card = H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    have e (A : Finset V) : block H A x = (H.neighborFinset x).filter (· ∈ A) :=
      Finset.ext fun y => by simp [block, and_comm]
    rw [e, e]
    simpa [low, high] using card_filter_add_card_filter_not (s := H.neighborFinset x)
      (fun y => H.degree y + 1 < h)
  have bd := card_le_card hb
  have he := card_erase_add_one hx
  omega

theorem cross_bound (h : ℕ) :
    (∑ x ∈ high H h, (H.degree x + 1)) ≤ (high H h).card ^ 2 +
      ∑ x ∈ low H h, (outside H x).card := by
  have hs := sum_le_sum (s := high H h) (upper_each H h)
  conv_rhs at hs => rw [sum_add_distrib, sum_const, smul_eq_mul, cross_swap, ← sq]
  refine hs.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro x hx
  apply card_le_card
  intro y hy
  obtain ⟨hu,he⟩ := mem_filter.mp hy
  have hd := (mem_filter.mp hu).2
  have hl := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨(mem_neighborFinset H x y).mpr he, by omega⟩

def size (i : ℕ) : ℤ := (fibre H i).card
def deficit (i : ℕ) : ℤ := (i : ℤ) - size H i
def excess (h : ℕ) : ℤ := ∑ x ∈ high H h, ((H.degree x : ℤ) + 1 - h)
def loss (h : ℕ) : ℤ := ∑ i ∈ range h, ((h : ℤ) - i) * deficit H i
def base (h : ℕ) (t : ℤ) : ℤ := (∑ i ∈ range h, (i : ℤ) * (i - (1 : ℤ))) + ((h : ℤ)-1)*t
def total (h : ℕ) : ℤ := ∑ i ∈ range h, deficit H i

theorem low_sum (h : ℕ) (f : V → ℤ) (g : ℕ → ℤ)
    (he : ∀ x, f x = g (H.degree x + 1)) :
    ∑ x ∈ low H h, f x = ∑ i ∈ range h, size H i * g i :=
  calc
  _ = ∑ i ∈ range h, ∑ x ∈ fibre H i, f x := by
    simpa [low,fibre] using (sum_fiberwise_eq_sum_filter univ (range h)
      (fun x => H.degree x + 1) f).symm
  _ = _ := sum_congr rfl fun i _ =>
    calc
    _ = ∑ _ ∈ fibre H i, g i :=
      sum_congr rfl fun x hx => (he x).trans (congrArg g (mem_filter.mp hx).2)
    _ = _ := by simp [size]

theorem high_card (h : ℕ) (t : ℤ)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t) :
    ((high H h).card : ℤ) = t + total H h := by
  have hp := card_filter_add_card_filter_not (s := univ) (fun x => H.degree x + 1 < h)
  have hl := low_sum H h (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hl
  change (low H h).card + (high H h).card = univ.card at hp
  rw [card_univ] at hp
  simp only [total,deficit,sum_sub_distrib]
  omega

theorem excess_sum (h : ℕ) : (∑ x ∈ high H h, ((H.degree x : ℤ) + 1)) =
    excess H h + (high H h).card * (h : ℤ) := by
  simp [excess, sum_sub_distrib]

theorem deficit_nonneg (cl : Cluster H) (i : ℕ) : 0 ≤ deficit H i :=
  sub_nonneg.mpr (Int.ofNat_le.mpr (capacity H cl i))

theorem excess_nonneg (h : ℕ) : 0 ≤ excess H h :=
  sum_nonneg fun x hx => (show 0 ≤ (H.degree x : ℤ) + 1 - h from by
    have := (mem_filter.mp hx).2
    omega)

theorem budget (h : ℕ) (t : ℤ)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t) :
    2 * (H.edgeFinset.card : ℤ) = base h t + loss H h + excess H h := by
  have hs := sum_filter_add_sum_filter_not univ (fun x => H.degree x + 1 < h)
    (fun x => (H.degree x : ℤ))
  change (∑ x ∈ low H h, (H.degree x : ℤ)) + (∑ x ∈ high H h, (H.degree x : ℤ)) = _ at hs
  conv_rhs at hs => rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hl := low_sum H h (fun x => (H.degree x : ℤ)) (fun i => (i : ℤ)-1) (fun _ => by simp)
  have hu := excess_sum H h
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, high_card H h t hn] at hu
  have halg :
      (∑ i ∈ range h, size H i * ((i : ℤ)-1)) + total H h * ((h : ℤ) - 1) =
      (∑ i ∈ range h, (i : ℤ) * (i - (1 : ℤ))) + loss H h := by
    rw [total, loss, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold deficit; ring
  unfold base
  linarith only [hs,hl,hu,halg]

def score (h : ℕ) (t : ℤ) : ℤ :=
  (t + total H h)^2 - h*t - (∑ i ∈ range h, deficit H i ^ 2) - loss H h

theorem cut_bound (cl : Cluster H) (h : ℕ) (t : ℤ)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t) :
    excess H h ≤ score H h t := by
  have cb := Int.ofNat_le.mpr (cross_bound H h)
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_pow, excess_sum,
    high_card H h t hn] at cb
  have hlo := low_sum H h (fun x => ((outside H x).card : ℤ)) (deficit H) (fun x => by
    have hp := demand H cl x
    simp only [deficit,size,Nat.cast_add,Nat.cast_one]
    omega)
  have alg :
      (∑ i ∈ range h, size H i * deficit H i) + loss H h +
      (∑ i ∈ range h, deficit H i ^ 2) = (h : ℤ) * total H h := by
    rw [total, loss, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold deficit; ring
  unfold score
  linarith only [cb,hlo,alg]
end P29
