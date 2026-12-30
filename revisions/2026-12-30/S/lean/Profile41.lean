import Short41
import EightRows

namespace P29.Profiles.Screen
open Finset Irregular29
variable {n h t : ℕ}

theorem legal_low (s : Fin n → ℕ) (h : ℕ) (cap : ∀ i, s i ≤ label i) :
    Legal (lv (extend s) (h-2)) := by
  have e (j : ℕ) : extend s j ≤ (j : ℤ) := by
    unfold extend
    split
    · rename_i hj
      have a := cap ⟨j-1,by omega⟩
      simp only [label] at a
      omega
    · omega
  have a := e (h-2+1)
  have b := e (h-2)
  refine ⟨?_,?_,fun i => ?_⟩
  · simp only [lv]; omega
  · simp only [lv]; omega
  · exact sub_nonneg.mpr (e _)

/-- A raw array, before assuming any graph, volume, support restriction or purity. -/
theorem surviving_two (p : Params n h t) (s : Fin n → ℕ)
    (cap : ∀ i, s i ≤ label i)
    (two : weight n (uv (extend s) h) = 2)
    (score : weight n (uv (extend s) h) ≤ cut h t (h-2) (lv (extend s) (h-2)))
    (eq : weight (h-2) (lv (extend s) (h-2)) + weight n (uv (extend s) h) =
      Scalar.minimum h t + Scalar.slack h t (base h t)) :
    let x := lv (extend s) (h-2)
    Scalar.slack h t (base h t) = 2 ∧ weight (h-2) x = Scalar.minimum h t ∧
    Scalar.Feasible h t (h-2) x ∧ Scalar.Exceptional h t (base h t) ∧
    x = Scalar.pure (Scalar.minimum h t) := by
  let x := lv (extend s) (h-2)
  have fe : Scalar.Feasible h t (h-2) x :=
    ⟨legal_low s h cap,le_trans (by omega) score⟩
  have lo := Scalar.minimal fe
  have hi := (Scalar.bounds h t (base h t) (by exact_mod_cast p.pos) (h-2)).small
  change weight (h-2) x + _ = _ at eq
  have hc : Scalar.slack h t (base h t) = 2 := by omega
  have hw : weight (h-2) x = Scalar.minimum h t := by omega
  have ex := (Scalar.two_iff _ _ _).mp hc
  obtain ⟨ha,hb,hu⟩ := ex.2.2 _ x fe hw
  have tail : x.u = fun _ => 0 := by
    funext i
    by_cases k : i < h-2
    · exact hu i k
    · simp [x,lv,show h-2-1-i = 0 by omega,extend]
  refine ⟨hc,hw,fe,ex,?_⟩
  change Vec.mk x.a x.b x.u = _
  rw [ha,hb,tail]
  rfl

/-- Center the volume at class h. Lower deficits enter with a positive sign. -/
theorem volume (p : Params n h t) (s : Fin n → ℕ) (mass : ∑ i, s i = n) :
    (∑ i, (s i : ℤ) * i.val) =
      base h t + weight (h-2) (lv (extend s) (h-2)) + weight n (uv (extend s) h) := by
  let f := extend s
  let g := fun i : ℕ => f i * ((i : ℤ) - h)
  have center : (∑ i, (s i : ℤ) * i.val) =
      (∑ i ∈ range (h+(n+3)), g i) + (n : ℤ)*((h : ℤ)-1) := by
    have enlarge : ∑ i ∈ range (n+1), g i = ∑ i ∈ range (h+(n+3)), g i := by
      refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
      simp only [mem_range] at hi
      simp [g,f,extend,show ¬ i ≤ n by omega]
    have m : (∑ i, (s i : ℤ)) = n := by exact_mod_cast mass
    rw [← enlarge, sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun i => g (i+1)),
      show g 0 = 0 by simp [g,f,extend], add_zero, ← m, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : f (i.val+1) = (s i : ℤ) := extend_at s i
    simp only [g,e,Nat.cast_add,Nat.cast_one]
    ring
  have hi : ∑ i ∈ range (n+3), g (h+i) = weight n (uv f h) := by
    rw [sum_range_succ',sum_range_succ',sum_range_succ',weight,accum_sum]
    simp only [g,uv,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    have a : (∑ i ∈ range n, f (h+(i+1+1+1)) *
        ((h : ℤ) + (i+1+1+1) - h)) = ∑ i ∈ range n, ((i : ℤ)+3) * f (h+(i+3)) :=
      sum_congr rfl fun i _ => by ring
    rw [a]; ring
  have lo : ∑ i ∈ range h, ((h : ℤ)-i) * ((i : ℤ)-f i) =
      weight (h-2) (lv f (h-2)) := by
    have hh := p.height
    obtain ⟨k,rfl⟩ := (show ∃ k, h = k+2 from ⟨h-2,by omega⟩)
    rw [reverse_low]
    simp only [weight,lv,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,accum_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show (k : ℤ)+2-↑(k-1-i) = (i : ℤ)+3 by omega]
  have alg : (∑ i ∈ range h, g i) + (∑ i ∈ range h, (i : ℤ))*((h : ℤ)-1) =
      (∑ i ∈ range h, (i : ℤ)*(i-(1:ℤ))) + weight (h-2) (lv f (h-2)) := by
    rw [← lo,sum_mul,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold g; ring
  have card : (n : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t := by
    have a := p.card
    unfold T at a
    rw [a,Nat.cast_add,Nat.cast_sum]
  rw [center,sum_range_add,hi,card,base]
  unfold f at alg ⊢
  linarith only [alg]

/-- The table, budget, capacity, mass, parity and score. No volume, purity,
    realisability or low support bound in this predicate. -/
def survived (s : Fin n → ℕ) (h t : ℕ) : Prop :=
  let k := h-2
  let f := extend s
  let x := lv f k
  let y := uv f h
  let v := weight n y
  let z := cut h t k x
  let X := (t : ℤ)+x.a+x.b+accum k x.u
  (∀ i, s i ≤ label i) ∧ (∑ i, s i) = n ∧
  v ≤ z ∧ (z-v)%2 = 0 ∧
  weight k x + v = Scalar.minimum h t + Scalar.slack h t (base h t) ∧
  (Rows X (f h) v y ∧ ∀ i, i < n → y.u i = 0)

theorem survived_iff (p : Params n h t) (s : Fin n → ℕ) :
    survived s h t ↔ Good h t s := by
  constructor
  · rintro ⟨cap,mass,score,parity,eq,row⟩
    refine ⟨cap,mass,?_,score,parity,eq,row,?_,?_⟩
    · rw [volume p s mass]
      unfold Scalar.slack at eq
      unfold target
      omega
    · intro i hi pos
      have y : Legal (uv (extend s) h) := by
        have z (j : ℕ) : 0 ≤ extend s j := by unfold extend; split <;> omega
        exact ⟨z _,z _,fun _ => z _⟩
      exact support (Scalar.bounds h t (base h t) (by exact_mod_cast p.pos) _)
        (legal_low s h cap) (weight_nonneg n y) score eq hi pos
    · intro v
      obtain ⟨_,hw,_,_,pure⟩ := surviving_two p s cap v score eq
      rw [hw,pure]
      exact ⟨rfl,rfl,fun _ _ => rfl⟩
  · intro a
    exact ⟨a.capacity,a.mass,a.test.1,a.test.2.1,a.test.2.2.1,a.test.2.2.2.1⟩

theorem survived_numeric (p : Params n h t) (s : Fin n → ℕ) :
    survived s h t ↔ G41.numeric s h t (G41.amount h t) :=
  (survived_iff p s).trans (G41.numeric_iff p s).symm

/-- The missing filter is decisive even if volume, parity and table shape hold. -/
theorem before_filter :
    let s : Fin 8 → ℕ := ![1,1,3,1,2,0,0,0]
    let x := lv (extend s) 2
    let y := uv (extend s) 4
    let v := weight 8 y
    (∀ i, s i ≤ label i) ∧ (∑ i, s i) = 8 ∧
    (∑ i, (s i : ℤ)*i.val) = 2 * target 4 2 ∧
    weight 2 x + v = Scalar.minimum 4 2 + Scalar.slack 4 2 (base 4 2) ∧
    v = 2 ∧ Rows (2+x.a+x.b+accum 2 x.u) (extend s 4) v y ∧
    (∀ i, i < 8 → y.u i = 0) ∧ x.b = 1 ∧
    (cut 4 2 2 x-v)%2 = 0 ∧ cut 4 2 2 x = -2 := by
  dsimp only
  rw [Eight.totals.2.2.1,Eight.totals.2.1,Eight.totals.2.2.2]
  unfold Rows
  decide +kernel

end P29.Profiles.Screen

/- Appendix A, before balance has been proved. Adapt the proofs of Ready.lean
   to use just the inequalities each step needs. -/
namespace P29.Build.Pre
open P29.Extremal Finset
variable {h t : ℕ} {u : Vec}

theorem x_bounds (total : U u ≤ (h : ℤ) - t) : (0 : ℤ) ≤ X t u ∧ X t u ≤ h := by
  have := U_nonneg u
  have := total
  unfold X; omega

theorem lo_pos (size : Q u ≤ (h : ℤ) - 1) {i : ℕ} (hi : i < h) : 0 ≤ lo h u i := by
  have hb := size
  have hi' := Q_at u i
  unfold lo
  by_cases hz : u i = 0
  · omega
  · nlinarith [mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ (u i : ℤ)-1 by omega)]

theorem span (total : U u ≤ (h : ℤ) - t) (size : Q u ≤ (h : ℤ) - 1) (i : ℕ) : 0 ≤ count h t u i ∧ count h t u i ≤ label h i := by
  unfold count label
  split
  · rename_i hi
    exact ⟨lo_pos size hi,by unfold lo;omega⟩
  · exact x_bounds total

theorem sums (size : Q u ≤ (h : ℤ) - 1) (f : ℕ → ℕ → ℤ) (hf : ∀ i, f i 0 = 0) :
    (∑ i ∈ range h, f i (u i)) = u.sum f := by
  have hs : u.support ⊆ range h := by
    intro i hi
    have hp := Finsupp.mem_support_iff.mp hi
    have hq := Q_at u i
    have ht := size
    rw [mem_range]
    nlinarith [mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ (u i : ℤ)-1 by omega)]
  exact (sum_subset hs fun i _ hn => by rw [Finsupp.notMem_support_iff.mp hn,hf]).symm

theorem range_sum (t : ℕ) (size : Q u ≤ (h : ℤ) - 1) :
    (∑ i : Fin (h+1), count h t u i) = (∑ i ∈ range h, (i : ℤ)) + t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => count h t u i),sum_range_succ]
  have hl : ∀ i ∈ range h, count h t u i = (↑(h-1-i) : ℤ) - u i :=
    fun i hi => by
      have := mem_range.mp hi
      rw [count,if_pos this,lo]
      omega
  rw [sum_congr rfl hl,sum_sub_distrib, sum_range_reflect (fun i => (i : ℤ)),
    sums size (fun _ n => (n : ℤ)) (by simp)]
  simp [count,X,U]

theorem dom (size : Q u ≤ (h : ℤ) - 1) (first : ∀ i, u i ≤ u 0) {i : ℕ} (_hi : i < h) :
    L h i (u i) ≤ L h 0 (u 0) := by
  by_cases hz : i = 0
  · simp [hz]
  have h1 := first i
  have h2 := gap_at u i
  have h3 := U_at u 0
  have h4 := size
  have h5 : (u i : ℤ) ≤ (i : ℤ)*u i := by
    nlinarith [mul_nonneg (show 0 ≤ (i : ℤ)-1 by omega) (Int.natCast_nonneg (u i))]
  simp only [L,Nat.cast_zero]
  nlinarith [mul_nonneg (show 0 ≤ (u 0 : ℤ) - u i by omega)
    (show 0 ≤ (h : ℤ) - 1 - u 0 - u i by omega)]

theorem cap_ordered (total : U u ≤ (h : ℤ) - t) (size : Q u ≤ (h : ℤ) - 1) (i j : ℕ) (hij : i < j) (hj : j ≤ h) :
    min (b h t u i) (b h t u j) ≤ count h t u i * count h t u j := by
  have hi : i < h := by omega
  by_cases hz : j < h ∧ u j = 0
  · have hn := mul_nonneg (span total size i).1 (span total size j).1
    exact (min_le_right _ _).trans (by simpa [lower_b hz.1,L,hz.2] using hn)
  refine (min_le_left _ _).trans ?_
  rw [lower_b hi, count,if_pos hi]
  have le : (u i : ℤ) ≤ count h t u j := by
    by_cases he : j < h
    · rw [count, if_pos he,lo]
      have hs := gap_at u j
      have hu := U_at u i
      have hq := size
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
  exact mul_le_mul_of_nonneg_left le (lo_pos size hi)

end P29.Build.Pre
