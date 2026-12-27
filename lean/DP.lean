import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
An ordered list of distinct labels models optional edges or whole edge orbits.
Coincident weight vectors do not identify labels. All residuals are signed.
-/

namespace P29.DP

variable {E V : Type*} [DecidableEq E] [Fintype V]
variable (w : E → V → ℤ)

/-- Actual feasible edge subsets, with all coordinate equations imposed at once. -/
def Choice (es : List E) (r : V → ℤ) :=
  {s : Finset E // s ⊆ es.toFinset ∧ (∑ e ∈ s, w e) = r}

/-- The coefficient table. The head is processed before the tail during decoding. -/
def count : List E → (V → ℤ) → ℕ :=
  List.rec (fun r ↦ if r = 0 then 1 else 0)
    (fun e _ tail r ↦ tail r + tail (r - w e))

omit [DecidableEq E] in
@[simp] theorem count_nil (r : V → ℤ) :
    count w [] r = if r = 0 then 1 else 0 := rfl

omit [DecidableEq E] in
theorem count_cons (e : E) (es : List E) (r : V → ℤ) :
    count w (e :: es) r = count w es r + count w es (r - w e) := rfl

variable {w} {e : E} {es : List E} {r : V → ℤ}

def skipHead (e : E) (s : Choice w es r) : Choice w (e :: es) r :=
  ⟨s.val, by rw [List.toFinset_cons]; exact s.property.1.trans (Finset.subset_insert _ _),
    s.property.2⟩

def includeHead (he : e ∉ es) (s : Choice w es (r - w e)) : Choice w (e :: es) r :=
  ⟨insert e s.val, by
    rw [List.toFinset_cons]
    exact Finset.insert_subset_insert e s.property.1, by
    have h : e ∉ s.val := fun h ↦ he (List.mem_toFinset.mp (s.property.1 h))
    rw [Finset.sum_insert h, s.property.2, add_sub_cancel]⟩

def splitHead (e : E) (s : Choice w (e :: es) r) :
    Choice w es r ⊕ Choice w es (r - w e) :=
  if h : e ∈ s.val then
    .inr ⟨s.val.erase e, by
      apply (Finset.subset_insert_iff_of_notMem (Finset.notMem_erase e s.val)).mp
      rw [← List.toFinset_cons]
      exact (Finset.erase_subset _ _).trans s.property.1, by
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm, Finset.add_sum_erase _ _ h, s.property.2]⟩
  else
    .inl ⟨s.val, by
      apply (Finset.subset_insert_iff_of_notMem h).mp
      rw [← List.toFinset_cons]
      exact s.property.1, s.property.2⟩

/-- The two disjoint branches record absence and presence of the first edge. -/
def branches (he : e ∉ es) :
    Choice w (e :: es) r ≃ Choice w es r ⊕ Choice w es (r - w e) where
  toFun := splitHead e
  invFun := Sum.elim (skipHead e) (includeHead he)
  left_inv s := by
    unfold splitHead
    split
    · exact Subtype.ext (Finset.insert_erase ‹_›)
    · rfl
  right_inv s := by
    cases s with
    | inl a =>
      have h : e ∉ a.val := fun h ↦ he (List.mem_toFinset.mp (a.property.1 h))
      simp [splitHead, skipHead, h]
      rfl
    | inr a =>
      have h : e ∉ a.val := fun h ↦ he (List.mem_toFinset.mp (a.property.1 h))
      simp [splitHead, includeHead, h]
      rfl

omit [Fintype V] in
theorem terminal (s : Choice w [] r) : s.val = ∅ ∧ r = 0 := by
  have h : s.val = ∅ := by simpa using s.property.1
  exact ⟨h, by simpa [h] using s.property.2.symm⟩

def terminalEquiv (w : E → V → ℤ) (r : V → ℤ) : Choice w [] r ≃ Fin (count w [] r) where
  toFun s := ⟨0, by simp [(terminal s).2]⟩
  invFun i := ⟨∅, Finset.empty_subset _, by
    have hi := i.isLt
    by_cases h : r = 0
    · simp [h]
    · simp [h] at hi⟩
  left_inv s := Subtype.ext (terminal s).1.symm
  right_inv i := by
    apply Fin.ext
    change 0 = i.val
    have hi := i.isLt
    change i.val < (if r = 0 then 1 else 0) at hi
    split at hi <;> omega

/-- Concatenation of intervals, with the skipHead interval first. -/
def coding (w : E → V → ℤ) : (es : List E) → es.Nodup → (r : V → ℤ) →
    Choice w es r ≃ Fin (count w es r)
  | [], _, r => terminalEquiv w r
  | e :: es, h, r =>
    (branches (List.nodup_cons.mp h).1).trans
      ((Equiv.sumCongr (coding w es (List.nodup_cons.mp h).2 r)
        (coding w es (List.nodup_cons.mp h).2 (r - w e))).trans finSumFinEquiv)

def rank (h : es.Nodup) (s : Choice w es r) : Fin (count w es r) := coding w es h r s

def unrank (h : es.Nodup) (i : Fin (count w es r)) : Choice w es r := (coding w es h r).symm i

@[simp] theorem rank_unrank (h : es.Nodup) (i : Fin (count w es r)) :
    rank h (unrank h i) = i := (coding w es h r).apply_symm_apply i

@[simp] theorem unrank_rank (h : es.Nodup) (s : Choice w es r) :
    unrank h (rank h s) = s := (coding w es h r).symm_apply_apply s

theorem rank_bound (h : es.Nodup) (s : Choice w es r) :
    (rank h s).val < count w es r := (rank h s).isLt

theorem rank_skip (h : (e :: es).Nodup) (s : Choice w es r) :
    (rank h (skipHead e s)).val = (rank (List.nodup_cons.mp h).2 s).val := by
  have hb := (branches (w := w) (r := r) (List.nodup_cons.mp h).1).apply_symm_apply (.inl s)
  change branches (List.nodup_cons.mp h).1 (skipHead e s) = .inl s at hb
  unfold rank
  rw [coding, Equiv.trans_apply, hb]
  rfl

theorem rank_include (h : (e :: es).Nodup) (s : Choice w es (r - w e)) :
    (rank h (includeHead (List.nodup_cons.mp h).1 s)).val =
    count w es r + (rank (List.nodup_cons.mp h).2 s).val := by
  have hb := (branches (w := w) (r := r) (List.nodup_cons.mp h).1).apply_symm_apply (.inr s)
  change branches (List.nodup_cons.mp h).1 (includeHead (List.nodup_cons.mp h).1 s) =
    .inr s at hb
  unfold rank
  rw [coding, Equiv.trans_apply, hb]
  rfl

theorem unrank_skip (h : (e :: es).Nodup) (i : Fin (count w (e :: es) r))
    (hi : i.val < count w es r) :
    unrank h i = skipHead e (unrank (List.nodup_cons.mp h).2 (w := w) (r := r) ⟨i.val, hi⟩) := by
  apply (coding w (e :: es) h r).injective
  apply Fin.ext
  change (rank h (unrank h i)).val = (rank h (skipHead _ _)).val
  rw [rank_unrank, rank_skip, rank_unrank]

omit [DecidableEq E] in
theorem residual_bound (i : Fin (count w (e :: es) r)) (hi : count w es r ≤ i.val) :
    i.val - count w es r < count w es (r - w e) := by
  have hj : i.val < count w es r + count w es (r - w e) := i.isLt
  omega

theorem unrank_include (h : (e :: es).Nodup) (i : Fin (count w (e :: es) r))
    (hi : count w es r ≤ i.val) :
    unrank h i = includeHead (List.nodup_cons.mp h).1
      (unrank (List.nodup_cons.mp h).2 (w := w) (r := r - w e)
        ⟨i.val - count w es r, residual_bound i hi⟩) := by
  apply (coding w (e :: es) h r).injective
  apply Fin.ext
  change (rank h (unrank h i)).val = (rank h (includeHead _ _)).val
  rw [rank_unrank, rank_include, rank_unrank]
  exact (Nat.add_sub_of_le hi).symm

/-- Independent finite-set count, used as a specification, never by the decoder. -/
def feasible (w : E → V → ℤ) (es : List E) (r : V → ℤ) : Finset (Finset E) :=
  es.toFinset.powerset.filter fun s ↦ (∑ e ∈ s, w e) = r

theorem count_eq_card (h : es.Nodup) : count w es r = (feasible w es r).card := by
  have f : ↥(feasible w es r) ≃ Choice w es r :=
    Equiv.subtypeEquivRight fun s ↦ by simp [feasible]
  exact ((Fintype.card_coe _).symm.trans
    ((Fintype.card_congr (f.trans (coding w es h r))).trans (Fintype.card_fin _))).symm

theorem count_eq_zero_iff (h : es.Nodup) : count w es r = 0 ↔ IsEmpty (Choice w es r) := by
  constructor
  · exact fun hz ↦ ⟨fun s ↦ Nat.not_lt_zero _ ((rank_bound h s).trans_le hz.le)⟩
  · intro he
    by_contra hn
    exact he.false (unrank h (w := w) (r := r) ⟨0, Nat.pos_of_ne_zero hn⟩)

omit [DecidableEq E] in
theorem negative_zero (hw : ∀ a z, 0 ≤ w a z) (z : V) (hr : r z < 0) :
    count w es r = 0 := by
  induction es generalizing r with
  | nil =>
    have h : r ≠ 0 := fun h ↦ by simp [h] at hr
    simp [h]
  | cons a es ih =>
    have h : (r - w a) z < 0 := lt_of_le_of_lt (sub_le_self _ (hw a z)) hr
    rw [count_cons, ih hr, ih h, zero_add]

open MvPolynomial

/-- Read an ordinary exponent vector as a signed residual. -/
def signed (d : V →₀ ℕ) : V → ℤ := fun z ↦ d z

omit [Fintype V] in
theorem signed_zero_iff (d : V →₀ ℕ) : signed d = 0 ↔ 0 = d := by
  constructor
  · intro h
    ext z
    simpa [signed, eq_comm] using congrFun h z
  · rintro rfl
    funext z
    simp [signed]

omit [Fintype V] in
theorem signed_sub {a d : V →₀ ℕ} (h : a ≤ d) : signed d - signed a = signed (d - a) := by
  funext z
  simp [signed, Finsupp.tsub_apply, Nat.cast_sub (h z)]

/-- The coefficient identity for arbitrary labelled factors, including repeated monomials. -/
theorem count_coeff (a : E → V →₀ ℕ) (d : V →₀ ℕ) (h : es.Nodup) :
    count (fun e ↦ signed (a e)) es (signed d) =
    coeff d (∏ e ∈ es.toFinset, (1 + monomial (a e) 1 : MvPolynomial V ℕ)) := by
  classical
  induction es generalizing d with
  | nil => simp [coeff_one, signed_zero_iff]
  | cons e es ih =>
    obtain ⟨he, ht⟩ := List.nodup_cons.mp h
    have hx : e ∉ es.toFinset := by simpa using he
    rw [count_cons, ih d ht, List.toFinset_cons, Finset.prod_insert hx, add_mul, one_mul,
      coeff_add, coeff_monomial_mul']
    by_cases ha : a e ≤ d
    · rw [if_pos ha, one_mul, signed_sub ha, ih _ ht]
    · rw [if_neg ha]
      have hn : ¬∀ z, a e z ≤ d z := fun hp ↦ ha hp
      obtain ⟨z, hz⟩ := not_forall.mp hn
      have hm : (signed d - signed (a e)) z < 0 := by
        simp only [signed, Pi.sub_apply]
        omega
      rw [negative_zero (w := fun b ↦ signed (a b)) (fun _ _ ↦ Int.natCast_nonneg _) z hm]

theorem coeff_card (a : E → V →₀ ℕ) (d : V →₀ ℕ) (h : es.Nodup) :
    coeff d (∏ e ∈ es.toFinset, (1 + monomial (a e) 1 : MvPolynomial V ℕ)) =
      (feasible (fun e ↦ signed (a e)) es (signed d)).card :=
  (count_coeff a d h).symm.trans (count_eq_card h)

/-- Per-point weight of a single edge or per-cycle weight of a whole orbit. -/
noncomputable def pairWeight (x y : V) (u v : ℕ) : V →₀ ℕ := Finsupp.single x u + Finsupp.single y v

omit [Fintype V] in
theorem pair_monomial (x y : V) (u v : ℕ) :
    monomial (pairWeight x y u v) 1 = (X x ^ u * X y ^ v : MvPolynomial V ℕ) := by
  rw [pairWeight, monomial_add_single, X_pow_eq_monomial, X_pow_eq_monomial]

/-- Equation (7), one factor per optional edge. -/
theorem edge_coeff (x y : E → V) (d : V →₀ ℕ) (h : es.Nodup) :
    count (fun e ↦ signed (pairWeight (x e) (y e) 1 1)) es (signed d) =
      coeff d (∏ e ∈ es.toFinset, (1 + X (x e) * X (y e) : MvPolynomial V ℕ)) := by
  rw [count_coeff (fun e ↦ pairWeight (x e) (y e) 1 1) d h]
  simp only [pair_monomial, pow_one]

/-- Number of selected edges incident with a given vertex, counting either endpoint. -/
def degree [DecidableEq V] (x y : E → V) (s : Finset E) (z : V) :=
  (s.filter fun e ↦ x e = z ∨ y e = z).card

omit [Fintype V] [DecidableEq E] in
theorem degree_sum [DecidableEq V] (x y : E → V) (s : Finset E)
    (hne : ∀ e ∈ s, x e ≠ y e) (z : V) :
    (∑ e ∈ s, signed (pairWeight (x e) (y e) 1 1)) z = (degree x y s z : ℤ) := by
  rw [Finset.sum_apply, degree, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h := hne a ha
  by_cases hx : x a = z
  · have hy : y a ≠ z := fun hy ↦ h (hx.trans hy.symm)
    simp [signed, pairWeight, hx, hy]
  · by_cases hy : y a = z <;> simp [signed, pairWeight, hx, hy]

/-- No graph assumptions are needed except that the listed edges are loop-free.
    The statement permits arbitrary signed demands. -/
theorem mem_feasible_edges [DecidableEq V] (x y : E → V) (s : Finset E)
    (hne : ∀ e ∈ es, x e ≠ y e) :
    s ∈ feasible (fun e ↦ signed (pairWeight (x e) (y e) 1 1)) es r ↔
      s ⊆ es.toFinset ∧ ∀ z, (degree x y s z : ℤ) = r z := by
  rw [feasible, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun hs ↦ ?_
  have gt : ∀ e ∈ s, x e ≠ y e := fun a ha ↦ hne a (List.mem_toFinset.mp (hs ha))
  rw [funext_iff]
  exact forall_congr' fun z ↦ by rw [degree_sum x y s gt]

/-- One index per distinct orbit, grouped by cycle pair. -/
def orbitLabels (pairs : Finset E) (g : E → ℕ) : Finset (Σ c : E, Fin (g c)) :=
  pairs.sigma fun _ ↦ Finset.univ

/-- A pair of lengths A and B contributes B/g at its first cycle and A/g at its second. -/
theorem orbit_coeff (pairs : Finset E) (x y : E → V) (A B g : E → ℕ) (d : V →₀ ℕ) :
    count (fun p : Σ c : E, Fin (g c) ↦
      signed (pairWeight (x p.1) (y p.1) (B p.1 / g p.1) (A p.1 / g p.1)))
      (orbitLabels pairs g).toList (signed d) =
    coeff d (∏ c ∈ pairs, (1 + X (x c) ^ (B c / g c) * X (y c) ^ (A c / g c) :
      MvPolynomial V ℕ) ^ g c) := by
  classical
  rw [count_coeff (fun p : Σ c : E, Fin (g c) ↦
    pairWeight (x p.1) (y p.1) (B p.1 / g p.1) (A p.1 / g p.1)) d
    (orbitLabels pairs g).nodup_toList, Finset.toList_toFinset, orbitLabels, Finset.prod_sigma]
  simp only [pair_monomial, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A directly evaluable endpoint weight. -/
def incidence [DecidableEq V] (x y : E → V) (e : E) (z : V) : ℤ :=
  (if x e = z then 1 else 0) + (if y e = z then 1 else 0)

omit [Fintype V] [DecidableEq E] in
theorem incidence_eq [DecidableEq V] (x y : E → V) :
    incidence x y = fun e ↦ signed (pairWeight (x e) (y e) 1 1) := by
  funext e z
  by_cases hx : x e = z <;> by_cases hy : y e = z <;> simp [incidence, signed, pairWeight, hx, hy]

/-- Direct bridge from (7) to the finite set of solutions of the pointwise degree equations. -/
theorem degree_coeff [DecidableEq V] (x y : E → V) (d : V →₀ ℕ) (h : es.Nodup)
    (hne : ∀ e ∈ es, x e ≠ y e) :
    coeff d (∏ e ∈ es.toFinset, (1 + X (x e) * X (y e) : MvPolynomial V ℕ)) =
      (es.toFinset.powerset.filter fun s ↦ ∀ z, degree x y s z = d z).card := by
  rw [← edge_coeff x y d h, count_eq_card h]
  congr 1
  ext s
  rw [mem_feasible_edges x y s hne, Finset.mem_filter, Finset.mem_powerset]
  simp [signed]

omit [DecidableEq E] in
theorem terminal_index (i : Fin (count w [] r)) : i.val = 0 ∧ r = 0 := by
  have hi : i.val < (if r = 0 then 1 else 0) := i.isLt
  split at hi
  · exact ⟨by omega, ‹r = 0›⟩
  · omega

omit [DecidableEq E] in
theorem empty_variables [IsEmpty V] (es : List E) : count w es r = 2 ^ es.length := by
  induction es generalizing r with
  | nil =>
    have h : r = 0 := funext fun z ↦ isEmptyElim z
    simp [h]
  | cons e es ih =>
    rw [count_cons, ih, ih, List.length_cons, pow_succ, mul_two]

end P29.DP
