import Cut
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace P29
variable {V : Type} [Fintype V] (H : SimpleGraph V) (h : ℕ)
local instance (priority := 2000) decCut (G : SimpleGraph V) : DecidableRel G.Adj := decAdj G

def missingHigh : SimpleGraph V where
  Adj x y := x ∈ high H h ∧ y ∈ high H h ∧ Hᶜ.Adj x y
  symm := ⟨fun _ _ a => ⟨a.2.1,a.1,a.2.2.symm⟩⟩
  loopless := ⟨fun _ a => a.2.2.ne rfl⟩

def mixedLow : SimpleGraph V where
  Adj x y := x ∈ low H h ∧ y ∈ low H h ∧ H.degree x ≠ H.degree y ∧ H.Adj x y
  symm := ⟨fun _ _ a => ⟨a.2.1,a.1,a.2.2.1.symm,a.2.2.2.symm⟩⟩
  loopless := ⟨fun _ a => a.2.2.1 rfl⟩

theorem high_split (x : V) (hx : x ∈ high H h) :
    H.degree x + 1 + (missingHigh H h).degree x =
      (high H h).card + (block H (low H h) x).card := by
  have split : (block H (low H h) x).card + (block H (high H h) x).card = H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    have e (A : Finset V) : block H A x = (H.neighborFinset x).filter (· ∈ A) :=
      Finset.ext fun y => by simp [block, and_comm]
    rw [e,e]
    simpa [low, high] using card_filter_add_card_filter_not (s := H.neighborFinset x)
      (fun y => H.degree y + 1 < h)
  have hp := card_filter_add_card_filter_not (s := (high H h).erase x) (H.Adj x)
  have a : ((high H h).erase x).filter (H.Adj x) = block H (high H h) x := by
    ext y
    simp only [mem_filter,mem_erase,block]
    exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨e.2.ne.symm,e.1⟩,e.2⟩⟩
  have b : ((high H h).erase x).filter (fun y => ¬H.Adj x y) =
      (missingHigh H h).neighborFinset x := by
    ext y
    rw [mem_neighborFinset]
    simp only [mem_filter,mem_erase,missingHigh,compl_adj,hx,true_and]
    grind
  rw [a,b,card_neighborFinset_eq_degree] at hp
  have := card_erase_add_one hx
  omega

theorem low_split (x : V) (hx : x ∈ low H h) :
    (mixedLow H h).degree x + (block H (high H h) x).card = (outside H x).card := by
  have hp := card_filter_add_card_filter_not (s := outside H x) (fun y => H.degree y + 1 < h)
  have a : (outside H x).filter (fun y => H.degree y + 1 < h) =
      (mixedLow H h).neighborFinset x := by
    ext y
    rw [mem_neighborFinset]
    simp only [outside,mem_filter,mem_neighborFinset,mixedLow,low,mem_univ,true_and]
    have := (mem_filter.mp hx).2
    grind
  have b : (outside H x).filter (fun y => ¬H.degree y + 1 < h) =
      block H (high H h) x := by
    ext y
    have := (mem_filter.mp hx).2
    simp only [outside,block,high,mem_filter,mem_neighborFinset,mem_univ,true_and]
    grind
  rwa [a,b,card_neighborFinset_eq_degree] at hp

theorem twice_inside (K : SimpleGraph V) (A : Finset V)
    (ha : ∀ x y, K.Adj x y → x ∈ A) :
    ∑ x ∈ A, K.degree x = 2*K.edgeFinset.card := by
  rw [← K.sum_degrees_eq_twice_card_edges]
  refine sum_subset (subset_univ A) fun x _ hn => ?_
  rw [← card_neighborFinset_eq_degree,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun y hy =>
    hn (ha x y ((mem_neighborFinset _ _ _).mp hy))

theorem cross_exact :
    (∑ x ∈ high H h, (H.degree x + 1)) + 2*(missingHigh H h).edgeFinset.card +
      2*(mixedLow H h).edgeFinset.card =
    (high H h).card ^ 2 + ∑ x ∈ low H h, (outside H x).card := by
  have hs := sum_congr (s₁ := high H h) rfl (high_split H h)
  have ls := sum_congr (s₁ := low H h) rfl (low_split H h)
  rw [sum_add_distrib,twice_inside (missingHigh H h) (high H h) (fun _ _ a => a.1)] at hs
  conv_rhs at hs => rw [sum_add_distrib,sum_const,
    smul_eq_mul,← sq,cross_swap]
  rw [sum_add_distrib,twice_inside (mixedLow H h) (low H h) (fun _ _ a => a.1)] at ls
  omega

theorem cut_exact (cl : Cluster H) (t : ℤ)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t) :
    score H h t = excess H h + 2*((missingHigh H h).edgeFinset.card : ℤ)
      + 2*((mixedLow H h).edgeFinset.card : ℤ) := by
  have cb := congrArg (Nat.cast : ℕ → ℤ) (cross_exact H h)
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,excess_sum,high_card H h t hn] at cb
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
