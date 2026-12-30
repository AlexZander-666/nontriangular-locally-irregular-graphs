import Widths41
import Ordered41

/-! A target-dependent coefficient table. u is the total increment of
the omitted prefix. Missing entries are read as zero. -/
namespace P29.DP
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype V]

def trimmed (w : E → V → ℤ) (d : V → ℤ) :
    List E → (V → ℤ) → (V → ℤ) → ℕ
  | [], u, r => if 0 ≤ r ∧ r ≤ d ∧ d ≤ r + u then (if r = 0 then 1 else 0) else 0
  | e :: es, u, r => if 0 ≤ r ∧ r ≤ d ∧ d ≤ r + u then
      trimmed w d es (u + w e) r + trimmed w d es (u + w e) (r - w e)
    else 0

theorem trimmed_exact {w : E → V → ℤ} (hw : ∀ e v, 0 ≤ w e v)
    (d : V → ℤ) (es : List E) (u r : V → ℤ) (le : r ≤ d) (room : d ≤ r + u) :
    trimmed w d es u r = count w es r := by
  induction es generalizing u r with
  | nil =>
    by_cases hr : 0 ≤ r
    · rw [trimmed,if_pos ⟨hr,le,room⟩,count_nil]
    · rw [trimmed,if_neg (fun h => hr h.1),count_nil,if_neg (fun e => hr (le_of_eq e.symm))]
  | cons e es ih =>
    by_cases hr : 0 ≤ r
    · have pos : 0 ≤ w e := hw e
      have skip : d ≤ r + (u + w e) := room.trans (by rw [← add_assoc]; exact le_add_of_nonneg_right pos)
      have take : d ≤ r - w e + (u + w e) := by rw [show r - w e + (u + w e) = r + u by abel]; exact room
      rw [trimmed,if_pos ⟨hr,le,room⟩,count_cons,ih _ _ le skip,
        ih _ _ ((sub_le_self _ pos).trans le) take]
    · have neg : ∃ z, r z < 0 := Classical.byContradiction fun h =>
        hr (fun z => le_of_not_gt (fun lt => h ⟨z,lt⟩))
      obtain ⟨z,hz⟩ := neg
      rw [trimmed,if_neg (fun h => hr h.1),negative_zero hw z hz]

theorem trimmed_target {w : E → V → ℤ} (hw : ∀ e v, 0 ≤ w e v)
    (d : V → ℤ) (es : List E) : trimmed w d es 0 d = count w es d :=
  trimmed_exact hw d es _ _ le_rfl (le_of_eq (add_zero _).symm)

end
end P29.DP

namespace P29.Orbits
open scoped Classical
open Finset
noncomputable section

theorem trimmed_K {C P : Type*} [Fintype C] [Fintype P] [DecidableEq C] [DecidableEq P]
    (n : C → ℕ) (x y : P → C) [∀ c, NeZero (n c)] (d : C →₀ ℕ) :
    DP.trimmed (increment n x y) (DP.signed d) (allLabels n x y) 0 (DP.signed d) =
      K n x y d :=
  have hw : ∀ z c, 0 ≤ increment n x y z c :=
    fun z c => Int.natCast_nonneg (exponents n x y z.1 c)
  have nd : (allLabels n x y).Nodup := nodup_toList _
  let e := (fixedEquiv n x y d).trans
    (DP.coding (increment n x y) (allLabels n x y) nd (DP.signed d))
  (DP.trimmed_target hw _ _).trans <|
    ((Nat.card_congr e).trans (Nat.card_fin _)).symm.trans (family_coeff n x y d)

variable {J : Type*} [Fintype J] {s : J → ℕ}

theorem shape_bound (s : J → ℕ) :
    Fintype.card (Shapes s) ≤ 2 ^ Fintype.card (Point s) := by
  simp only [Shapes,Fintype.card_pi,Point,Fintype.card_sigma,Fintype.card_fin]
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    (Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj).trans
      ((composition_card (s i)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem cycles_bound (q : Shapes s) :
    Fintype.card (CycleLabels q) ≤ Fintype.card (Point s) :=
  let e := cyclicIndex (profile_rep s q)
  Fintype.card_le_of_injective (fun c => e ⟨c,0⟩)
    (fun _ _ eq => congrArg Sigma.fst (e.injective eq))


theorem states_bound (q : Shapes s) (needs : J → ℕ) (h : ℕ)
    (bd : ∀ i, needs i ≤ h+2) :
    Fintype.card ((c : CycleLabels q) → Fin (needs c.1 + 1)) ≤
      (h+3) ^ Fintype.card (Point s) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hb := prod_le_prod (s := univ) (fun c _ => Nat.zero_le _)
    (fun c _ => Nat.add_le_add_right (bd (Sigma.fst (c : CycleLabels q))) 1)
  refine hb.trans ?_
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (by omega) (cycles_bound q)

variable [LinearOrder J]

theorem factors_bound (q : Shapes s) :
    Fintype.card (Cross (labelClass q)) ≤ (Fintype.card (Point s))^2 :=
  (Fintype.card_subtype_le _).trans <| by
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul (cycles_bound q) (cycles_bound q)

omit [Fintype J] in
theorem choices_bound (q : Shapes s) (h : ℕ) (bd : ∀ i, s i ≤ h+2)
    (p : Cross (labelClass q)) :
    Nat.gcd (labelLength q p.val.1) (labelLength q p.val.2) + 1 ≤ h+3 :=
  have le : labelLength q p.val.1 ≤ s p.val.1.1 :=
    Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp p.val.1.2.1.property)
  Nat.add_le_add_right ((Nat.gcd_le_left _ (Nat.pos_of_ne_zero (NeZero.ne _))).trans
    (le.trans (bd _))) 1

end
end P29.Orbits

namespace P29.Profiles
open Orbits
theorem trimmed_L {n : ℕ} (s : Fin n → ℕ) :
    DP.trimmed (w s) (DP.signed (request s)) (orderedEdges s) 0 (DP.signed (request s)) =
      L s :=
  (DP.trimmed_target (w := w s) (fun _ _ => Int.natCast_nonneg _) _ _).trans (ordered_total s)
end P29.Profiles

namespace P29.DP
open Finset

theorem pascal_sum (g : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (g+1), g.choose k * f k) +
      (∑ k ∈ range (g+1), g.choose k * f (k+1)) =
    ∑ k ∈ range (g+2), (g+1).choose k * f k := by
  have shift := sum_range_succ' (fun k => g.choose k * f k) (g+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self g), zero_mul,add_zero] at shift
  rw [shift,sum_range_succ' (fun k => (g+1).choose k * f k) (g+1)]
  simp only [Nat.choose_succ_succ',add_mul,sum_add_distrib,Nat.choose_zero_right]
  ac_rfl

/-- Distinct orbit labels of one block have equal increments. Grouping
them produces the binomial transition without identifying the labels. -/
theorem grouped_step {E V : Type*} [Fintype V] (w : E → V → ℤ)
    (block rest : List E) (u r : V → ℤ) (same : ∀ e ∈ block, w e = u) :
    count w (block ++ rest) r =
      ∑ k ∈ range (block.length+1), block.length.choose k * count w rest (r - k • u) := by
  induction block generalizing r with
  | nil => simp
  | cons a block ih =>
    have tail : ∀ e ∈ block, w e = u := fun e m => same e (List.mem_cons_of_mem _ m)
    have step (k : ℕ) : r - u - k • u = r - (k+1) • u := by rw [succ_nsmul]; abel
    rw [List.cons_append,count_cons,same a List.mem_cons_self,ih r tail,ih (r-u) tail]
    simp only [step,List.length_cons]
    exact pascal_sum block.length (fun k => count w rest (r - k • u))

end P29.DP
