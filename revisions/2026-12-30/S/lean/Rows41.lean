import Mass41
import EightRows
import Controls
import Pruning41

/-! Check exactly the finite rows used in the paper. -/
namespace P29.Profiles.Rows41
open Irregular29 Finset
noncomputable section

def four : Fin 4 → ℕ := ![1,0,3,0]
def disjoint5 : Fin 5 → ℕ := ![0,2,3,0,0]
def leaf5 : Fin 5 → ℕ := ![1,1,2,1,0]

theorem small_budgets :
    (base 3 1 = 4 ∧ Scalar.minimum 3 1 = 2 ∧ target 3 1 = 3 ∧
      Scalar.slack 3 1 (base 3 1) = 0) ∧
    (base 3 2 = 6 ∧ Scalar.minimum 3 2 = 1 ∧ target 3 2 = 4 ∧
      Scalar.slack 3 2 (base 3 2) = 1) ∧
    (base 4 3 = 17 ∧ Scalar.minimum 4 3 = 1 ∧ target 4 3 = 10 ∧
      Scalar.slack 4 3 (base 4 3) = 2) := by
  unfold target Scalar.slack
  norm_num only [Nat.cast_ofNat]
  rw [← Scan.first_eq (by decide : (1:ℤ) ≤ 1) (by decide : (1:ℤ) < 3),
      ← Scan.answer_eq (by decide : (1:ℤ) ≤ 1) (by decide : (1:ℤ) < 3),
      ← Scan.first_eq (by decide : (1:ℤ) ≤ 2) (by decide : (2:ℤ) < 3),
      ← Scan.answer_eq (by decide : (1:ℤ) ≤ 2) (by decide : (2:ℤ) < 3),
      ← Scan.first_eq (by decide : (1:ℤ) ≤ 3) (by decide : (3:ℤ) < 4),
      ← Scan.answer_eq (by decide : (1:ℤ) ≤ 3) (by decide : (3:ℤ) < 4)]
  decide +kernel

theorem scores :
    [Scan.score 4 2 0 0, Scan.score 4 2 1 0, Scan.score 4 2 2 1,
      Scan.score 4 2 2 0] = [-4,-1,-2,2] ∧
    Scan.test 4 2 14 = true ∧ Scan.test 4 3 17 = true ∧
    Scan.test 3 1 4 = false ∧ Scan.test 3 2 6 = false := by decide +kernel

theorem admitted : Good 3 1 four ∧ Good 3 2 disjoint5 ∧ Good 3 2 leaf5 := by
  obtain ⟨⟨_,m1,t1,b1⟩,⟨_,m2,t2,b2⟩,_⟩ := small_budgets
  refine ⟨?_,?_,?_⟩
  all_goals constructor
  all_goals first | decide +kernel | skip
  all_goals try first | rw [t1]; decide +kernel | rw [t2]; decide +kernel
  all_goals
    unfold tests
    dsimp only
    norm_num only [Nat.cast_ofNat]
    first | rw [m1,b1] | rw [m2,b2]
    refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
    all_goals try unfold Rows
    all_goals decide +kernel

/-- Eliminate the tail and use the common q+v budget at height three. -/
theorem shape3 {n t : ℕ} (s : Profile n 3 t)
    (hb : Scalar.minimum 3 t + Scalar.slack 3 t (base 3 t) = 2) :
    let x := low s
    let v := excessOf s
    let f := extend s.val
    0 ≤ x.a ∧ 0 ≤ x.b ∧ x.u 0 = 0 ∧ x.a+2*x.b+v = 2 ∧
    (v = 0 → f 3 = (t : ℤ)+x.a+x.b) ∧
    v ≤ ((t : ℤ)+x.a+x.b)^2 - 3*t - x.a^2 - x.b^2 - (x.a+2*x.b) := by
  have z : (low s).u 0 = 0 := by simp [low,lv,extend]
  have ha : 0 ≤ (low s).a := by
    have := (capacity_ext s 2).2
    norm_num [low,lv]; omega
  have hc : 0 ≤ (low s).b := by
    have := (capacity_ext s 1).2
    norm_num [low,lv]; omega
  have e : weight 1 (low s) + excessOf s = 2 := s.property.test.2.2.1.trans hb
  have r : Rows ((t : ℤ)+(low s).a+(low s).b+accum 1 (low s).u)
    (extend s.val 3) (excessOf s) (uv (extend s.val) 3) := s.property.test.2.2.2.1.1
  have c : excessOf s ≤ cut 3 t 1 (low s) := s.property.test.1
  norm_num [Rows,cut,weight,accum,z] at e r c
  exact ⟨ha,hc,z,e,by omega,c⟩

theorem all_four (s : Profile 4 3 1) : s.val = four := by
  obtain ⟨_,m,_,b⟩ := small_budgets.1
  obtain ⟨a,d,u,e,_,c⟩ := shape3 s (by norm_num [m,b])
  have v := (high_shape s).1
  have rel := (high_shape s).2.1
  norm_num at rel
  have hv : excessOf s = 0 := by
    by_contra nz
    have x : (low s).b = 0 := by omega
    have y : (low s).a ≤ 1 := by omega
    norm_num [x] at c
    nlinarith
  have db : (low s).b = 0 := by
    by_contra ne
    have ha : (low s).a = 0 := by omega
    have hd : (low s).b = 1 := by omega
    norm_num [ha,hd,hv] at c
  have q : shortCode s = shortCode (⟨four,admitted.1⟩ : Profile 4 3 1) := by
    have x := capacity_ext s 4
    have y := capacity_ext s 5
    have f : extend s.val 4 = 0 := by omega
    have g : extend s.val 5 = 0 := by omega
    have k : (low s).u 1 = 0 := by simp [low,lv,extend]
    change shortCode s = (⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
    simp [shortCode,db,u,k,f,g]
  exact congrArg Subtype.val (short_injective Small.param4 q)

theorem all_five (s : Profile 5 3 2) : s.val = disjoint5 ∨ s.val = leaf5 := by
  obtain ⟨_,m,_,b⟩ := small_budgets.2.1
  obtain ⟨a,d,u,e,center,_⟩ := shape3 s (by norm_num [m,b])
  have v := (high_shape s).1
  have rel := (high_shape s).2.1
  norm_num at rel center
  have cap := capacity_ext s 3
  have x := capacity_ext s 4
  have y := capacity_ext s 5
  have k : (low s).u 1 = 0 := by simp [low,lv,extend]
  have nz : 0 < (low s).a ∨ 0 < (low s).b := by
    by_contra! no
    have ha : (low s).a = 0 := by omega
    have hd : (low s).b = 0 := by omega
    have c := (shape3 s (by norm_num [m,b])).2.2.2.2.2
    norm_num [ha,hd] at c
    omega
  by_cases z : excessOf s = 0
  · have f : extend s.val 4 = 0 := by omega
    have g : extend s.val 5 = 0 := by omega
    have db : (low s).b = 1 := by omega
    have q : shortCode s = shortCode (⟨disjoint5,admitted.2.1⟩ : Profile 5 3 2) := by
      change shortCode s = (⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
      simp [shortCode,db,u,k,f,g]
    exact Or.inl (congrArg Subtype.val (short_injective Small.param5 q))
  · have f : extend s.val 4 = 1 := by omega
    have g : extend s.val 5 = 0 := by omega
    have db : (low s).b = 0 := by omega
    have q : shortCode s = shortCode (⟨leaf5,admitted.2.2⟩ : Profile 5 3 2) := by
      change shortCode s = (⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩)
      simp [shortCode,db,u,k,f,g]
    exact Or.inr (congrArg Subtype.val (short_injective Small.param5 q))

theorem all_eight (s : Profile 8 4 2) (v : excessOf s = 2) :
    s.val = Eight.first ∨ s.val = Eight.second := by
  have purity := s.property.test.2.2.2.2.2 v
  have b : (low s).b = 0 := purity.2.1
  have u : (low s).u 0 = 0 := purity.2.2 0 (by decide)
  have k : (low s).u 1 = 0 := purity.2.2 1 (by decide)
  have rel := (high_shape s).2.1
  norm_num at rel
  have x := capacity_ext s 5
  have y := capacity_ext s 6
  by_cases z : extend s.val 6 = 0
  · have f : extend s.val 5 = 2 := by omega
    have q : shortCode s = shortCode (⟨Eight.first,Eight.screened.1⟩ : Profile 8 4 2) := by
      change shortCode s = (⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩)
      simp [shortCode,b,u,k,f,z]
    exact Or.inl (congrArg Subtype.val (short_injective Eight.parameters q))
  · have f : extend s.val 5 = 0 := by omega
    have g : extend s.val 6 = 1 := by omega
    have q : shortCode s = shortCode (⟨Eight.second,Eight.screened.2⟩ : Profile 8 4 2) := by
      change shortCode s = (⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩)
      simp [shortCode,b,u,k,f,g]
    exact Or.inr (congrArg Subtype.val (short_injective Eight.parameters q))

theorem eight_demands :
    (need Eight.first 2, need Eight.first 3, need Eight.first 4) = (2,2,3) ∧
    (need Eight.second 2, need Eight.second 3, need Eight.second 5) = (2,1,5) ∧
    (∀ v : Orbits.Point Eight.first, v.1 = 4 →
       Orbits.degreeAt Eight.first (available Eight.first) v = 3) ∧
    Orbits.degreeAt Eight.second (available Eight.second) Eight.lastPoint = 4 := by
  decide +kernel

theorem impossible_included :
    (¬ Nonempty (Real Eight.second)) ∧
    Fintype.card (Orbits.Point (Orbits.aSize Eight.second (need Eight.second))) ≤
      8 - T (4-5+1) :=
  ⟨fun ⟨x⟩ ↦ Eight.empty_second x,
    numerical_triangular_mass (⟨Eight.second,Eight.screened.2⟩ : Profile 8 4 2)⟩

/-- An omitted edge cannot help the zero query in a table pruned for (1,1). -/
theorem single_pair :
    let w : Unit → Fin 2 → ℤ := fun _ _ ↦ 1
    DP.trimmed w (fun _ ↦ 1) [()] 0 0 = 0 ∧ DP.count w [()] 0 = 1 ∧
    DP.trimmed w (fun _ ↦ 1) [()] 0 (fun _ ↦ 1) = 1 := by
  dsimp only
  refine ⟨?_,by decide +kernel,?_⟩
  · rw [DP.trimmed,if_neg]
    intro bad
    have contra := bad.2.2 (0 : Fin 2)
    exact absurd contra (by decide)
  · rw [DP.trimmed_target (by intros; decide)]
    decide +kernel

/-- Each orientation is attached to its own cycle. -/
theorem cycles42 :
    let g := Nat.gcd 4 2
    let w : Bool → Fin 2 → ℤ := fun _ ↦ ![↑(2/g),↑(4/g)]
    g = 2 ∧ DP.count w [false,true] ![1,2] = 2 ∧ DP.count w [false,true] ![1,1] = 0 := by
  decide +kernel

open Orbits

/-- In a nested pair of edge sets, equality of degrees forces equality at either end. -/
theorem end_eq {n : ℕ} {s : Fin n → ℕ} {A B : Finset (Candidate s)}
    (h : A ⊆ B) (v : Point s) (hd : degreeAt s A v = degreeAt s B v) :
    A.filter (fun e ↦ e.val.2 = v) = B.filter (fun e ↦ e.val.2 = v) := by
  have left := card_le_card (filter_subset_filter (fun e ↦ e.val.1 = v) h)
  apply eq_of_subset_of_card_le (filter_subset_filter _ h)
  unfold degreeAt at hd
  omega

/-- Saturated upper endpoints force all the edges of a valid template. -/
theorem forced_count {n : ℕ} (s : Fin n → ℕ) (A : Finset (Candidate s))
    (valid : ∀ v, degreeAt s A v = need s v.1)
    (sat : ∀ e ∈ A, degreeAt s (available s) e.val.2 = need s e.val.2.1) : L s = 1 := by
  have forced (x : Real s) : x.val = A := by
    have sub : A ⊆ x.val := by
      intro e he
      have hd := (x.property e.val.2).trans (sat e he).symm
      have mem : e ∈ x.val.filter (fun f ↦ f.val.2 = e.val.2) := by
        rw [end_eq (support_edges s x) _ hd]
        exact mem_filter.mpr ⟨support_edges s ⟨A,valid⟩ he,rfl⟩
      exact (mem_filter.mp mem).1
    refine Subset.antisymm (fun e he ↦ ?_) sub
    have hd := (valid e.val.2).trans (x.property e.val.2).symm
    have mem : e ∈ A.filter (fun f ↦ f.val.2 = e.val.2) := by
      rw [end_eq sub _ hd]
      exact mem_filter.mpr ⟨he,rfl⟩
    exact (mem_filter.mp mem).1
  have he := Nat.card_congr (numbering s)
  rw [Nat.card_fin] at he
  rw [← he, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y ↦ Subtype.ext ((forced x).trans (forced y).symm)⟩,⟨⟨A,valid⟩⟩⟩

theorem L_small : L four = 1 ∧ L disjoint5 = 1 ∧ L leaf5 = 1 := by
  refine ⟨forced_count four ∅ ?_ ?_,forced_count disjoint5 ∅ ?_ ?_,
    forced_count leaf5 ((available leaf5).filter fun e ↦ e.val.2.1 = 3) ?_ ?_⟩
  all_goals decide +kernel

theorem rank_zero {n : ℕ} (s : Fin n → ℕ) (h : L s = 1) :
    let i : Fin (L s) := ⟨0, by omega⟩
    numbering s ((numbering s).symm i) = i :=
  (numbering s).apply_symm_apply _

/-- The scores for the last two orders use no scan. -/
theorem end_scores (t : ℤ) :
    Scan.score (t+1) t 1 0 = t-1 ∧ Scan.score (t+2) t 1 0 = -1 ∧
    Scan.score (t+2) t 2 1 = -2 ∧ Scan.score (t+2) t 2 0 = 2*t-2 := by
  unfold Scan.score
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

/-- Tie the published quotas directly to the scalar budget, with no minimiser input. -/
theorem quota_rows {h t : ℕ} (ht : 2 ≤ t) (hd : h-t = 1 ∨ h-t = 2) :
    let H : ℤ := h
    let q := Scalar.minimum H t
    let c := Scalar.slack H t (base h t)
    let w : ℤ := if H % 2 = 1 then 1 else 2
    let z := (H+w)/2
    (h-t = 1 → Extremal.Three H t q c w (H-2) (H-1) 1 (H-1-z) (z-1) z) ∧
    (h-t = 2 → Extremal.Three H t q c 1 (H-3) (H-2) 2 (H-4) (H-2) H) := by
  have lower : (1:ℤ) ≤ t := by omega
  have upper : (t:ℤ) < h := by omega
  obtain ⟨u,m⟩ := Extremal.min_exists lower (show 1 ≤ (h:ℤ)-t by omega)
  have parity := Extremal.base_mod h t
  rw [Translate.base_eq] at parity
  dsimp only
  rw [Translate.min_eq lower upper m,Translate.budget_eq lower upper m]
  exact ⟨fun _ ↦ Extremal.case_one m (by omega) (by omega) parity,
    fun _ ↦ Extremal.case_two m (by omega) (by omega) parity⟩

theorem last_label {n h t : ℕ} (p : Params n h t) (ht : 2 ≤ t) : h+2 ≤ n := by
  have hh := p.height
  have lower : ∀ k : ℕ, 3 ≤ k → k ≤ T k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide +kernel
    | succ i hi ih =>
      unfold T at *
      rw [sum_range_succ]
      omega
  rw [p.card]
  exact Nat.add_le_add (lower h hh) ht

end
end P29.Profiles.Rows41
