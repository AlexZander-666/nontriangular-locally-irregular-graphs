import Bridge
open SimpleGraph Finset Irregular29
open scoped Classical
noncomputable section
namespace P29
variable {V : Type} [Fintype V] (H : SimpleGraph V)
local instance (priority := 2000) useDU (G : SimpleGraph V) : DecidableRel G.Adj := decAdj G

def upperVec (h : ℕ) : Vec :=
  ⟨size H (h+1),size H (h+2),fun k => size H (h+(k+3))⟩

theorem upper_legal (h : ℕ) : Legal (upperVec H h) := by
  simp [Legal,upperVec,size]

theorem upper_sum (h : ℕ) (g : ℕ → ℤ) :
    (∑ x ∈ high H h, g (H.degree x + 1 - h)) =
    ∑ i ∈ range (Fintype.card V + 3), size H (h+i) * g i := by
  let idx := fun x => H.degree x + 1 - h
  have hf (i : ℕ) : ((high H h).filter fun x => idx x = i) = fibre H (h+i) := by
    ext x
    simp only [idx,high,fibre,mem_filter,mem_univ,true_and]
    omega
  have bd (x : V) (_ : x ∈ high H h) : idx x ∈ range (Fintype.card V + 3) := by
    have := H.degree_lt_card_verts x
    rw [mem_range]; unfold idx; omega
  rw [← sum_fiberwise_of_maps_to bd]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _ ∈ ((high H h).filter fun x => idx x = i), g i :=
      sum_congr rfl fun _ hx => congrArg g (mem_filter.mp hx).2
    _ = _ := by simp [hf,size]

theorem upper_mass (h : ℕ) :
    ((high H h).card : ℤ) = size H h + (upperVec H h).a + (upperVec H h).b +
      accum (Fintype.card V) (upperVec H h).u := by
  have hu := upper_sum H h (fun _ => 1)
  rw [sum_range_succ',sum_range_succ',sum_range_succ'] at hu
  simp only [sum_const, nsmul_eq_mul,mul_one,Nat.add_zero] at hu
  rw [hu,accum_sum]; unfold upperVec; dsimp; ring

theorem upper_weight (h : ℕ) :
    excess H h = weight (Fintype.card V) (upperVec H h) := by
  have hu := upper_sum H h (fun i => i)
  have he : excess H h = ∑ x ∈ high H h, (↑(H.degree x + 1 - h) : ℤ) :=
    sum_congr rfl fun x hx => by have := (mem_filter.mp hx).2;omega
  rw [he, hu, sum_range_succ', sum_range_succ', sum_range_succ', weight, accum_sum]
  simp only [upperVec, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    mul_zero,add_zero]
  rw [add_comm _ (∑ k ∈ range (Fintype.card V), ((k : ℤ) + 3) * size H (h+(k+3))),add_assoc]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · ring

def Restricted (n : ℕ) : Prop :=
  let x := lowerVec H n
  let y := upperVec H (n+2)
  (Rows (high H (n+2)).card (size H (n+2)) (excess H (n+2)) y ∧
    ∀ i, i < Fintype.card V → y.u i = 0) ∧
  (∀ i, i < n → 0 < x.u i → (i : ℤ) + 3 + excess H (n+2) ≤ 4 ∧
    (i ≠ 0 → i = 1 ∧ excess H (n+2) = 0 ∧ x.u i = 1)) ∧
  (excess H (n+2) = 2 → x.a = loss H (n+2) ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0)

theorem all_equalities (n : ℕ) (t : ℤ) (ht : 1 ≤ t) (cl : Cluster H)
    (hn : (Fintype.card V : ℤ) = (∑ i ∈ range (n+2), (i : ℤ)) + t)
    (he : (H.edgeFinset.card : ℤ) = Scalar.I (↑(n+2 : ℕ)) t (base (n+2) t)) :
    Restricted H n := by
  have hb := budget H (n+2) t hn
  have hc := cut_bound H cl (n+2) t hn
  have hm := (high_card H (n+2) t hn).symm.trans (upper_mass H (n+2))
  rw [he,weighted,upper_weight] at hb
  rw [upper_weight,score_vec] at hc
  rw [mass,← add_assoc,← add_assoc] at hm
  have hh := Scalar.compression ht (lower_legal H cl n) (upper_legal H (n+2)) hc hb hm
  simp only [Restricted,upper_weight,high_card H (n+2) t hn,mass,← add_assoc,weighted]
  refine ⟨hh.1,hh.2.1,fun hw => ?_⟩
  obtain ⟨ha,hb',hu⟩ := hh.2.2 hw
  refine ⟨?_,hb',hu⟩
  rw [weight,hb',accum_zero _ _ (fun i hi => by simp [hu i hi])]
  ring

end P29
