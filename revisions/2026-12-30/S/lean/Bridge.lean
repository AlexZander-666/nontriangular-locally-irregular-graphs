import Scalar
import Mathlib.Algebra.BigOperators.Intervals

open Irregular29 Finset SimpleGraph
open scoped Classical
noncomputable section
namespace P29
variable {V : Type} [Fintype V] (H : SimpleGraph V)
local instance (priority := 2000) useD (G : SimpleGraph V) : DecidableRel G.Adj := decAdj G

theorem accum_sum (n : ℕ) (f : ℕ → ℤ) : accum n f = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [accum,sum_range_succ]

def lowerVec (n : ℕ) : Vec :=
  ⟨deficit H (n+1),deficit H n,fun k => deficit H (n-1-k)⟩

theorem reverse_low (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (n+2), f i = f (n+1) + f n + accum n (fun k => f (n-1-k)) := by
  rw [sum_range_succ, sum_range_succ, accum_sum,sum_range_reflect]
  ring

theorem lower_legal (cl : Cluster H) (n : ℕ) : Legal (lowerVec H n) :=
  ⟨deficit_nonneg H cl _,deficit_nonneg H cl _,fun _ => deficit_nonneg H cl _⟩

theorem mass (n : ℕ) : total H (n+2) = (lowerVec H n).a + (lowerVec H n).b +
    accum n (lowerVec H n).u := reverse_low n (deficit H)

theorem weighted (n : ℕ) : loss H (n+2) = weight n (lowerVec H n) := by
  rw [loss,reverse_low]
  simp only [weight,lowerVec,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,accum_sum]
  have tail : ∀ k ∈ range n, (n : ℤ) + 2 - ↑(n-1-k) = (k : ℤ) + 3 :=
    fun k hk => by have := mem_range.mp hk;omega
  congr 1
  · ring
  · exact sum_congr rfl fun k hk => congrArg (· * deficit H (n-1-k)) (tail k hk)

theorem score_vec (n : ℕ) (t : ℤ) :
    score H (n+2) t = cut (↑(n+2 : ℕ)) t n (lowerVec H n) := by
  rw [score, mass, weighted, reverse_low]
  simp only [cut,lowerVec]
  ring

theorem parameter (n : ℕ) (t : ℤ) (cl : Cluster H)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t) :
    Scalar.Feasible (↑(n+2 : ℕ)) t n (lowerVec H n) :=
  ⟨lower_legal H cl n, (score_vec H n t) ▸
    (excess_nonneg H (n+2)).trans (cut_bound H cl (n+2) t hn)⟩

theorem weak_bound (n : ℕ) (t : ℤ) (cl : Cluster H)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t) :
    base (n+2) t + Scalar.minimum (↑(n+2 : ℕ)) t ≤ 2 * (H.edgeFinset.card : ℤ) := by
  rw [budget H (n+2) t hn,weighted]
  exact (add_le_add_right (Scalar.minimal (parameter H n t cl hn)) _).trans
    (le_add_of_nonneg_right (excess_nonneg H _))

theorem high_exact (h : ℕ) (hv : excess H h = 0) (x : V) (hx : x ∈ high H h) :
    H.degree x + 1 = h := by
  have hp (y : V) (hy : y ∈ high H h) : (0 : ℤ) ≤ (H.degree y : ℤ) + 1 - h := by
    have := (mem_filter.mp hy).2
    omega
  have he := single_le_sum hp hx
  unfold excess at hv
  have := hp x hx
  omega

theorem upper_full (cl : Cluster H) (h : ℕ) (hv : excess H h = 0) (x : V)
    (hx : x ∈ high H h) : (high H h).card + (block H (low H h) x).card = H.degree x + 1 := by
  have he : (high H h).erase x = block H (high H h) x := by
    ext y
    simp only [mem_erase,block,mem_filter]
    exact ⟨fun a => ⟨a.2,cl x y a.1.symm (Nat.add_right_cancel
      ((high_exact H h hv x hx).trans (high_exact H h hv y a.2).symm))⟩,
      fun a => ⟨a.2.ne.symm,a.1⟩⟩
  have e (A : Finset V) : block H A x = (H.neighborFinset x).filter (· ∈ A) :=
    Finset.ext fun y => by simp [block, and_comm]
  have hs := card_erase_add_one hx
  rw [he,e] at hs
  rw [e,← card_neighborFinset_eq_degree]
  have part := card_filter_add_card_filter_not (s := H.neighborFinset x)
    (fun y => H.degree y + 1 < h)
  simp only [low,high,mem_filter,mem_univ,true_and] at hs ⊢
  omega

theorem low_only (cl : Cluster H) (n : ℕ)
    (hp : (lowerVec H n).b = 0) (hz : ∀ k, k < n → (lowerVec H n).u k = 0)
    (x : V) (hx : x ∈ low H (n+2)) (y : V) (hy : y ∈ outside H x) :
    H.degree x + 1 = n+1 := by
  have pos := card_pos.mpr (show (outside H x).Nonempty from ⟨y,hy⟩)
  have d := demand H cl x
  have hl := (mem_filter.mp hx).2
  have hn : deficit H (H.degree x + 1) ≠ 0 := by
    unfold deficit size
    omega
  change deficit H n = 0 at hp
  by_cases h1 : H.degree x + 1 = n
  · exact False.elim (hn (h1.symm ▸ hp))
  by_cases h2 : H.degree x + 1 < n
  · have e : n-1-(n-1-(H.degree x+1)) = H.degree x + 1 := by omega
    have hi := hz (n-1-(H.degree x+1)) (by omega)
    simp only [lowerVec,e] at hi
    contradiction
  · omega

theorem no_spare (n : ℕ) (t : ℤ) (cl : Cluster H)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t)
    (hv : excess H (n+2) = 0)
    (hp : (lowerVec H n).b = 0) (hz : ∀ k, k < n → (lowerVec H n).u k = 0) :
    score H (n+2) t ≤ 0 := by
  have contained (x : V) (hx : x ∈ low H (n+2)) : outside H x ⊆ block H (high H (n+2)) x := by
    intro y hy
    obtain ⟨ha,hne⟩ := mem_filter.mp hy
    have had := (mem_neighborFinset H x y).mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩,had⟩
    have ha' := low_only H cl n hp hz x hx y hy
    have hb' := low_only H cl n hp hz y (mem_filter.mpr ⟨mem_univ _,h⟩) x
      (mem_filter.mpr ⟨(mem_neighborFinset H y x).mpr had.symm,Ne.symm hne⟩)
    exact hne (Nat.add_right_cancel (hb'.trans ha'.symm))
  have hu := sum_congr rfl (upper_full H cl (n+2) hv)
  rw [sum_add_distrib, sum_const, smul_eq_mul, cross_swap, ← sq] at hu
  have cb := Int.ofNat_le.mpr ((Nat.add_le_add_left
    (sum_le_sum (fun x hx => card_le_card (contained x hx))) _).trans_eq hu)
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_pow, excess_sum,
    high_card H (n+2) t hn] at cb
  have hlo := low_sum H (n+2) (fun x => ((outside H x).card : ℤ)) (deficit H) (fun x => by
    have hpx := demand H cl x
    simp only [deficit,size,Nat.cast_add,Nat.cast_one]
    omega)
  have alg (h : ℕ) :
      (∑ i ∈ range h, size H i * deficit H i) + loss H h +
      (∑ i ∈ range h, deficit H i ^ 2) = (h : ℤ) * total H h := by
    rw [total, loss, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold deficit; ring
  unfold score
  have ha := alg (n+2)
  push_cast at ha cb ⊢
  linarith only [cb,hlo,ha,hv]

theorem lower_bound (n : ℕ) (t : ℤ) (cl : Cluster H)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t) :
    Scalar.I (↑(n+2 : ℕ)) t (base (n+2) t) ≤ H.edgeFinset.card := by
  have hw := weak_bound H n t cl hn
  unfold Scalar.I
  split
  · rename_i he
    have parity := he.1
    by_contra! hnlt
    have hb := budget H (n+2) t hn
    rw [weighted] at hb
    have hp := parameter H n t cl hn
    have hm := Scalar.minimal hp
    have hv := excess_nonneg H (n+2)
    have hw' : weight n (lowerVec H n) = Scalar.minimum (↑(n+2 : ℕ)) t := by omega
    obtain ⟨ha,hb',hu⟩ := he.2.2 n _ hp hw'
    have hs := no_spare H n t cl hn (by omega) hb' hu
    rw [score_vec,cut,ha,hb',accum_zero _ _ hu,
      accum_zero (fun i => (lowerVec H n).u i ^ 2) n (fun i hi => by simp [hu i hi]),hw'] at hs
    have hc := he.2.1
    simp only [cut, Scalar.pure, accum,weight,
      mul_zero,add_zero,sub_zero] at hs hc
    linarith
  · omega
