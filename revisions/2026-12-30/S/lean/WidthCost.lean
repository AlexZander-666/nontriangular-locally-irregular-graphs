import Short41
import Manuscript

namespace P29.G41
open Finset Orbits Profiles
open scoped Classical
noncomputable section

def W (x : ℕ) := x.log2+1
def M (h : ℕ) := 5*(h+2)
def R (h : ℕ) := 12*(h+1)^2
def S (h : ℕ) := (h+3)^M h
def B (n h : ℕ) := W (R h) + W n * n + (M h)^2 + 1

theorem fits (x : ℕ) : x < 2^W x := Nat.lt_log2_self

theorem width {x b : ℕ} (pos : 0 < b) (lt : x < 2^b) : W x ≤ b := by
  by_cases h : x = 0
  · subst x; exact pos
  · exact (Nat.log2_lt h).mpr lt

theorem factor_bits {x n : ℕ} (le : x ≤ n) : x.factorial ≤ 2^(W n*n) :=
  calc
    _ ≤ n.factorial := Nat.factorial_le le
    _ ≤ n^n := Nat.factorial_le_pow _
    _ ≤ (2^W n)^n := Nat.pow_le_pow_left (fits n).le _
    _ = _ := (pow_mul _ _ _).symm

theorem subset_bits {E V : Type*} [Fintype V] (w : E → V → ℤ) (es : List E)
    (r : V → ℤ) : DP.count w es r ≤ 2^es.length := by
  induction es generalizing r with
  | nil => simp only [DP.count_nil,List.length_nil,pow_zero]; split <;> omega
  | cons a es ih =>
    rw [DP.count_cons,List.length_cons,pow_succ,mul_two]
    exact Nat.add_le_add (ih _) (ih _)

theorem trimmed_bits {E V : Type*} [Fintype V] (w : E → V → ℤ) (d : V → ℤ)
    (es : List E) (u r : V → ℤ) : DP.trimmed w d es u r ≤ 2^es.length := by
  induction es generalizing u r with
  | nil => rw [DP.trimmed,List.length_nil,pow_zero]; split_ifs <;> omega
  | cons a es ih =>
    rw [DP.trimmed,List.length_cons,pow_succ,mul_two]
    split
    · exact Nat.add_le_add (ih _ _) (ih _ _)
    · exact Nat.zero_le _

/-- Any partial accumulation in a binomial update, with zero or more terms omitted. -/
theorem merged_bits {E V : Type*} [Fintype V] (w : E → V → ℤ) (block rest : List E)
    (u r : V → ℤ) (same : ∀ e ∈ block, w e = u)
    {A : Finset ℕ} (sub : A ⊆ range (block.length+1)) :
    (∑ k ∈ A, block.length.choose k * DP.count w rest (r - k • u)) ≤
        2^(block.length+rest.length) := by
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← DP.grouped_step w block rest u r same,← List.length_append]
  exact subset_bits _ _ _

theorem choose_bits (g k : ℕ) : g.choose k ≤ 2^g := by
  induction g generalizing k with
  | zero => cases k <;> simp
  | succ g ih =>
    cases k with
    | zero => rw [Nat.choose_zero_right]; exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ,mul_two]
      exact Nat.add_le_add (ih _) (ih _)

theorem mask_bits {α : Type*} [DecidableEq α] (A : Finset α) (xs : List α) :
    Three.pack A xs < 2^xs.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,Three.bit_pack,List.getElem?_eq_none hi]
  simp

theorem intersection_bits {α : Type*} [DecidableEq α] (A D : Finset α) (xs : List α) :
    (Three.pack A xs &&& Three.pack D xs) < 2^xs.length :=
  Nat.and_le_left.trans_lt (mask_bits _ _)

variable {J : Type*} [Fintype J] [LinearOrder J] {s : J → ℕ}
abbrev Pairs (q : Shapes s) := Cross (labelClass q)
abbrev LabelsOf (q : Shapes s) :=
  Labels (labelLength q) (fun p : Pairs q => p.val.1) (fun p => p.val.2)
abbrev Space (q : Shapes s) := (c : CycleLabels q) × Fin (labelLength q c)

omit [LinearOrder J] in
theorem span_card (q : Shapes s) : Fintype.card (Space q) = Fintype.card (Point s) := by
  rw [← Fintype.card_congr (cyclicIndex (profile_rep s q))]
  simp only [Space,Fintype.card_sigma,Fintype.card_fin,ZMod.card]

def embed (q : Shapes s) (z : LabelsOf q) : Space q × Space q :=
  (⟨z.1.val.1,⟨z.2.val,z.2.isLt.trans_le (Nat.gcd_le_left _ (Nat.pos_of_ne_zero (NeZero.ne _)))⟩⟩,
   ⟨z.1.val.2,0⟩)

omit [Fintype J] in
theorem embed_inj (q : Shapes s) : Function.Injective (embed q) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have ea : a.val.1 = b.val.1 := congrArg (fun z => z.1.1) eq
  have eb : a.val.2 = b.val.2 := congrArg (fun z => z.2.1) eq
  have ee : a = b := Subtype.ext (Prod.ext ea eb)
  subst b
  have ei : i.val = j.val := congrArg (fun z => z.1.2.val) eq
  rw [Fin.ext ei]

theorem label_bound (q : Shapes s) :
    Fintype.card (LabelsOf q) ≤ (Fintype.card (Point s))^2 := by
  refine (Fintype.card_le_of_injective _ (embed_inj q)).trans_eq ?_
  rw [Fintype.card_prod,span_card,pow_two]

theorem labels_length (q : Shapes s) :
    (allLabels (labelLength q) (fun p : Pairs q => p.val.1) (fun p => p.val.2)).length ≤
      (Fintype.card (Point s))^2 := by
  unfold allLabels DP.orbitLabels
  rw [length_toList,univ_sigma_univ,card_univ]
  exact label_bound q

theorem space_bits (s needs : J → ℕ) :
    Nat.card (Row s needs) ≤ 2^((Fintype.card (Point s))^2) := by
  refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_finset]
  apply Nat.pow_le_pow_right (by decide)
  refine (Fintype.card_subtype_le _).trans_eq ?_
  rw [Fintype.card_prod,pow_two]

theorem coeff_bound (q : Shapes s) (needs : J → ℕ) :
    coefficient needs q ≤ 2^((Fintype.card (Point s))^2) := by
  rw [← fixed_eq_coeff needs (profile_rep s q)]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (space_bits s needs)

theorem orbit_bound (s needs : J → ℕ) :
    partitionSum s needs ≤ 2^((Fintype.card (Point s))^2) := by
  rw [← row_formula]
  exact (Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective).trans
    (space_bits s needs)

omit [LinearOrder J] in
theorem factorials {N : ℕ} (bs : ∀ i, s i ≤ N) :
    (∏ i, (s i).factorial) ≤ 2^(W N*Fintype.card (Point s)) := by
  simp only [Point,Fintype.card_sigma,Fintype.card_fin,Finset.mul_sum,← prod_pow_eq_pow_sum]
  refine prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => ?_
  rw [pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ((bs i).trans (fits _).le) _)

theorem partial_numerator (s needs : J → ℕ) {N : ℕ} (bs : ∀ i, s i ≤ N)
    (A : Finset (Shapes s)) :
    (∑ q ∈ A, (∏ i, multiplicity (q i))*coefficient needs q) ≤
      2^((Fintype.card (Point s))^2 + W N * Fintype.card (Point s)) := by
  refine (sum_le_sum_of_subset (subset_univ A)).trans ?_
  rw [exact_numerator,row_formula,pow_add]
  exact Nat.mul_le_mul (orbit_bound s needs) (factorials bs)

end
end P29.G41

namespace P29.G41
open Finset Orbits Profiles
open scoped Classical
noncomputable section
variable {n h t : ℕ}

/-- Every partial centralizer product is bounded, even for unit cycles. -/
theorem centralizer (q : Nat.Partition n) (A : Finset ℕ) (sub : A ⊆ q.parts.toFinset) :
    (∏ a ∈ A, a ^ q.parts.count a * (q.parts.count a).factorial) ≤ n.factorial := by
  have hpos : 0 < Orbits.weight q := by
    obtain ⟨σ,hσ⟩ := shape_surjective q
    rw [← shape_weight]
    exact Fintype.card_pos_iff.mpr ⟨⟨σ,hσ⟩⟩
  rw [weight_formula] at hpos
  refine (prod_le_prod_of_subset_of_one_le' sub ?_).trans ?_
  · intro a ha _
    exact Nat.mul_pos (Nat.pow_pos (q.parts_pos (Multiset.mem_toFinset.mp ha)))
      (Nat.factorial_pos _)
  · exact le_of_not_gt (fun lt => hpos.ne' (Nat.div_eq_of_lt lt))

abbrev sizes (r : Profile n h t) := aSize r.val (need r.val)
abbrev demands (r : Profile n h t) := aNeed r.val (need r.val)

theorem size_le (p : Params n h t) (r : Profile n h t) :
    ∀ i, sizes r i ≤ h+2 :=
  fun i => (r.property.capacity i.val).trans ((numerical_width p r).2 i)

theorem demand_le (p : Params n h t) (r : Profile n h t) :
    ∀ i, demands r i ≤ h+2 :=
  fun i => (Nat.sub_le _ _).trans ((numerical_width p r).2 i)

theorem upper_n (p : Params n h t) : n ≤ h^2 := by
  have hu := sum_le_card_nsmul (range h) id (h-1)
    (fun i hi => Nat.le_sub_one_of_lt (mem_range.mp hi))
  simp only [card_range,smul_eq_mul,id_eq] at hu
  have hc := p.card
  unfold T at hc
  have hh := p.height
  have ht := p.lt
  rw [Nat.mul_sub,Nat.mul_one,← pow_two] at hu
  have hp : h ≤ h^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem order_bound (r : Profile n h t) :
    (∏ i, (r.val i).factorial) ≤ 2^(W n*n) := by
  have hu : ∀ i, r.val i ≤ n := fun i => (r.property.capacity i).trans i.isLt
  have hb := factorials hu
  simpa only [Point,Fintype.card_sigma,Fintype.card_fin,r.property.mass] using hb

theorem edge_count (r : Profile n h t) :
    (orderedEdges r.val).length ≤ (Fintype.card (Point (sizes r)))^2 := by
  let g : ↥(available r.val) → Candidate (sizes r) := fun e =>
    let h := (mem_filter.mp e.property).2
    ⟨(⟨⟨e.val.val.1.1,size_pos _ e.val.val.1,h.1⟩,e.val.val.1.2⟩,
       ⟨⟨e.val.val.2.1,size_pos _ e.val.val.2,h.2⟩,e.val.val.2.2⟩),e.val.property⟩
  have hin : Function.Injective g := fun _ _ eq =>
    Subtype.ext (congrArg (includeEdge r.val (need r.val)) eq)
  rw [orderedEdges,length_sort,← Fintype.card_coe]
  refine (Fintype.card_le_of_injective g hin).trans ((Fintype.card_subtype_le _).trans_eq ?_)
  rw [Fintype.card_prod,pow_two]

theorem suffix_bound (p : Params n h t) (r : Profile n h t)
    (es : List (Candidate r.val)) (short : es.length ≤ (orderedEdges r.val).length)
    (v : Point r.val → ℤ) :
    DP.count (w r.val) es v ≤ 2^(M h)^2 :=
  (subset_bits _ _ _).trans (Nat.pow_le_pow_right (by decide)
    (short.trans ((edge_count r).trans (Nat.pow_le_pow_left (numerical_mass p r) _))))

theorem L_bound (p : Params n h t) (r : Profile n h t) :
    L r.val ≤ 2^(M h)^2 := by
  rw [← ordered_total]
  exact suffix_bound p r _ le_rfl _

theorem rank_bits (p : Params n h t) (r : Profile n h t) (i : Fin (L r.val)) :
    i.val < 2^(M h)^2 := i.isLt.trans_le (L_bound p r)

theorem term_bound (p : Params n h t) (r : Profile n h t) :
    term r.val ≤ 2^(M h)^2 :=
  (orbit_bound (sizes r) (demands r)).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (numerical_mass p r) _))

theorem prefix_bound (p : Params n h t) (A : Finset (Profile n h t))
    (f : Profile n h t → ℕ) (le : ∀ r, f r ≤ 2^(W n*n)*2^(M h)^2) :
    W (∑ r ∈ A, f r) ≤ B n h := by
  have ha : A.card ≤ 2^W (R h) :=
    (card_le_univ _).trans ((quadratic_list p).trans (fits (R h)).le)
  refine width (by unfold B; omega) ?_
  have hu := sum_le_card_nsmul A f _ (fun r _ => le r)
  rw [smul_eq_mul] at hu
  rw [B,pow_succ,add_assoc,pow_add,pow_add]
  refine hu.trans_lt ((Nat.mul_le_mul_right _ ha).trans_lt ?_)
  exact lt_mul_of_one_lt_right (by positivity) (by decide)

theorem labelled_prefix (p : Params n h t) (A : Finset (Profile n h t)) :
    W (∑ r ∈ A, (n.factorial / ∏ i, (r.val i).factorial) * L r.val) ≤ B n h :=
  prefix_bound p A _ fun r => Nat.mul_le_mul
    ((Nat.div_le_self _ _).trans (factor_bits le_rfl)) (L_bound p r)

theorem ordinary_prefix (p : Params n h t) (A : Finset (Profile n h t)) :
    W (∑ r ∈ A, term r.val) ≤ B n h :=
  prefix_bound p A _ fun r => (term_bound p r).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem outputs (p : Params n h t) :
    W (Nat.card (Opt n)) ≤ B n h ∧ W (N n) ≤ B n h := by
  rw [labelled_count p,active_count p]
  exact ⟨labelled_prefix p _,ordinary_prefix p _⟩

end
end P29.G41
