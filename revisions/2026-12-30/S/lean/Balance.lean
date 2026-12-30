import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Realization of class totals by balancing external degrees -/

namespace P29.Balance
open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [LinearOrder I]
  (c : V → I) (M : V → V → ℕ)

def fiber (i : I) : Finset V := univ.filter fun x ↦ c x = i

omit [DecidableEq V] in
@[simp] theorem in_fiber (i : I) (x : V) : x ∈ fiber c i ↔ c x = i := by simp [fiber]

/-- An undirected zero-one matrix with only cross-class edges. -/
structure Valid : Prop where
  sym : ∀ x y, M x y = M y x
  bound : ∀ x y, M x y ≤ 1
  same : ∀ x y, c x = c y → M x y = 0

def deg (x : V) : ℕ := ∑ y, M x y

def block (i j : I) : ℕ := ∑ x ∈ fiber c i, ∑ y ∈ fiber c j, M x y

def energy : ℕ := ∑ x, deg M x ^ 2

def point (a x : V) : ℕ := if x = a then 1 else 0

def unit (a z x y : V) : ℕ :=
  point a x * point z y + point z x * point a y

omit [Fintype V] in
theorem unit_sym (a z x y : V) : unit a z x y = unit a z y x := by
  unfold unit
  ring

theorem unit_deg (a z x : V) : deg (unit a z) x = point a x + point z x := by
  simp [deg, unit, sum_add_distrib, point]

theorem unit_block (a z : V) (i j : I) :
    block c (unit a z) i j =
      point (c a) i * point (c z) j + point (c z) i * point (c a) j := by
  simp only [block, unit, sum_add_distrib, ← mul_sum, ← sum_mul, point, sum_ite_eq', in_fiber]
  simp only [eq_comm]

omit [Fintype V] in
theorem unit_le (a z : V) (az : a ≠ z)
    (h : M a z = 1) (hs : M z a = 1) (x y : V) : unit a z x y ≤ M x y := by
  by_cases ha : x = a
  · subst x
    by_cases hy : y = z
    · subst y
      simp [unit, point, h, az]
    · simp [unit, point, hy, az]
  by_cases hz : x = z
  · subst x
    by_cases hy : y = a
    · subst y
      simp [unit, point, hs, ha]
    · simp [unit, point, ha, hy]
  simp [unit, point, ha, hz]

/-- Move az to bz. The old and new edge units are symmetric. -/
def move (a b z x y : V) := M x y + unit b z x y - unit a z x y

variable {c M} {a b z : V}

omit [LinearOrder I] [Fintype V] in
theorem move_spec (h : Valid c M) (az : M a z = 1) (bz : M b z = 0)
    (ab : c a = c b) :
    Valid c (move M a b z) ∧
    ∀ x y, move M a b z x y + unit a z x y = M x y + unit b z x y := by
  have caz : c a ≠ c z := fun he ↦ by have := h.same a z he; omega
  have cbz : c b ≠ c z := ab ▸ caz
  have u := unit_le M a z (fun e ↦ caz (congrArg c e)) az ((h.sym z a).trans az)
  have v := unit_le (fun x y ↦ 1 - M x y) b z (fun e ↦ cbz (congrArg c e))
    (by simp [bz]) (by simp [h.sym z b, bz])
  have spec (x y : V) : move M a b z x y + unit a z x y = M x y + unit b z x y := by
    exact Nat.sub_add_cancel (le_trans (u x y) (Nat.le_add_right _ _))
  refine ⟨⟨?_, ?_, ?_⟩, spec⟩
  · intro x y
    rw [move, move, h.sym x y, unit_sym b z x y, unit_sym a z x y]
  · intro x y
    have := v x y
    have := h.bound x y
    have := spec x y
    omega
  · intro x y xy
    have zero : unit b z x y = 0 := by
      by_cases xb : x = b
      · subst x
        have yz : y ≠ z := fun e ↦ cbz (xy.trans (congrArg c e))
        simp [unit, point, yz, show b ≠ z from fun e ↦ cbz (congrArg c e)]
      by_cases xz : x = z
      · subst x
        have yb : y ≠ b := fun e ↦ cbz ((xy.trans (congrArg c e)).symm)
        simp [unit, point, xb, yb]
      simp [unit, point, xb, xz]
    rw [move, h.same x y xy, zero]
    simp

theorem move_block (ab : c a = c b) {N : V → V → ℕ}
    (spec : ∀ x y, N x y + unit a z x y = M x y + unit b z x y) :
    block c N = block c M := by
  funext i j
  have h := sum_congr (s₁ := fiber c i) rfl fun x _ ↦
    sum_congr (s₁ := fiber c j) rfl fun y _ ↦ spec x y
  simp only [sum_add_distrib] at h
  change block c N i j + block c (unit a z) i j =
    block c M i j + block c (unit b z) i j at h
  rw [unit_block, unit_block, ab] at h
  exact Nat.add_right_cancel h

theorem move_degrees {N : V → V → ℕ}
    (spec : ∀ x y, N x y + unit a z x y = M x y + unit b z x y) (x : V) :
    deg N x + point a x = deg M x + point b x := by
  have h := sum_congr (s₁ := univ) rfl fun y _ ↦ spec x y
  simp only [sum_add_distrib] at h
  change deg N x + deg (unit a z) x = deg M x + deg (unit b z) x at h
  rw [unit_deg, unit_deg] at h
  omega

theorem move_energy {N : V → V → ℕ}
    (spec : ∀ x y, N x y + unit a z x y = M x y + unit b z x y)
    (gap : deg M b + 2 ≤ deg M a) : energy N < energy M := by
  have ab : a ≠ b := by intro e; subst b; omega
  have ha := move_degrees spec a
  have hb := move_degrees spec b
  simp [point, ab, Ne.symm ab] at ha hb
  have improve : deg N a ^ 2 + deg N b ^ 2 < deg M a ^ 2 + deg M b ^ 2 := by
    rw [← ha, hb]
    ring_nf
    omega
  let s := (univ : Finset V).erase a
  have sa : a ∈ (univ : Finset V) := mem_univ _
  have sb : b ∈ s := mem_erase.mpr ⟨Ne.symm ab, mem_univ _⟩
  have same : ∑ x ∈ s.erase b, deg N x ^ 2 = ∑ x ∈ s.erase b, deg M x ^ 2 := by
    refine sum_congr rfl (fun x hx ↦ ?_)
    obtain ⟨xb, hxs⟩ := mem_erase.mp hx
    have xa := (mem_erase.mp hxs).1
    have hx' := move_degrees spec x
    simp [point, xa, xb] at hx'
    rw [hx']
  unfold energy
  rw [← sum_erase_add _ _ sa, ← sum_erase_add _ _ sa, ← sum_erase_add _ _ sb,
    ← sum_erase_add _ _ sb, same]
  omega

omit [DecidableEq V] in
omit [LinearOrder I] in
theorem find_edge (h : Valid c M) (lt : deg M b < deg M a) :
    ∃ z, M a z = 1 ∧ M b z = 0 := by
  by_contra n
  have le : deg M a ≤ deg M b := by
    refine sum_le_sum (fun y _ ↦ ?_)
    have := h.bound a y
    have bad : ¬(M a y = 1 ∧ M b y = 0) := fun he ↦ n ⟨y, he⟩
    omega
  exact Nat.not_le.mpr lt le

omit [DecidableEq V] [Fintype V] in
theorem unequal_average {s : Finset V} {f : V → ℕ} {d : ℕ}
    (avg : ∑ x ∈ s, f x = s.card * d) (bad : ∃ x ∈ s, f x ≠ d) :
    (∃ x ∈ s, d < f x) ∧ (∃ y ∈ s, f y < d) := by
  obtain ⟨z, hz, hne⟩ := bad
  have eq : ∑ x ∈ s, f x = ∑ _x ∈ s, d := by simp [avg]
  constructor
  · by_contra no
    have le (x) (hx : x ∈ s) : f x ≤ d := Nat.le_of_not_gt (fun h ↦ no ⟨x, hx, h⟩)
    exact (sum_lt_sum le ⟨z, hz, lt_of_le_of_ne (le z hz) hne⟩).ne eq
  · by_contra no
    have le (x) (hx : x ∈ s) : d ≤ f x := Nat.le_of_not_gt (fun h ↦ no ⟨x, hx, h⟩)
    exact (sum_lt_sum le ⟨z, hz, lt_of_le_of_ne (le z hz) (Ne.symm hne)⟩).ne eq.symm

variable [Fintype I]

omit [DecidableEq V] in
theorem block_sum (i : I) : ∑ j, block c M i j = ∑ x ∈ fiber c i, deg M x := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl (fun x _ ↦ sum_fiberwise univ c (M x))

omit [DecidableEq V] in
theorem balance (h : Valid c M) (d : I → ℕ)
    (tot : ∀ i, ∑ j, block c M i j = (fiber c i).card * d i) :
    ∃ N, Valid c N ∧ block c N = block c M ∧ ∀ x, deg N x = d (c x) := by
  classical
  let P := fun k ↦ ∃ N, Valid c N ∧ block c N = block c M ∧ energy N = k
  have ex : ∃ k, P k := ⟨energy M, M, h, rfl, rfl⟩
  obtain ⟨N, vn, bn, en⟩ := Nat.find_spec ex
  refine ⟨N, vn, bn, fun x ↦ ?_⟩
  by_contra bad
  have avg := tot (c x)
  rw [← bn, block_sum] at avg
  obtain ⟨⟨a, ha, hi⟩, ⟨b, hb, lo⟩⟩ :=
    unequal_average avg ⟨x, (in_fiber _ _ _).mpr rfl, bad⟩
  have ab : c a = c b := ((in_fiber _ _ _).mp ha).trans ((in_fiber _ _ _).mp hb).symm
  obtain ⟨z, az, bz⟩ := find_edge vn (lo.trans hi)
  obtain ⟨valid, spec⟩ := move_spec vn az bz ab
  have lower := move_energy spec (by omega)
  have min := Nat.find_min' ex ⟨_, valid, (move_block ab spec).trans bn, rfl⟩
  exact Nat.not_lt.mpr (en.trans_le min) lower

variable (c) (e : I → I → ℕ) (d : I → ℕ)

/-- Necessary block conditions. The diagonal is zero because only external edges are used. -/
structure Quotas : Prop where
  sym : ∀ i j, e i j = e j i
  diag : ∀ i, e i i = 0
  cap : ∀ i j, e i j ≤ (fiber c i).card * (fiber c j).card
  total : ∀ i, ∑ j, e i j = (fiber c i).card * d i

omit [DecidableEq V] [Fintype I] in
theorem block_sym (v : Valid c M) (i j : I) : block c M i j = block c M j i := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl (fun y _ ↦ sum_congr rfl (fun x _ ↦ v.sym x y))

omit [DecidableEq V] [Fintype I] in
theorem block_diag (v : Valid c M) (i : I) : block c M i i = 0 := by
  refine sum_eq_zero (fun x hx ↦ sum_eq_zero (fun y hy ↦ v.same x y ?_))
  exact ((in_fiber _ _ _).mp hx).trans ((in_fiber _ _ _).mp hy).symm

omit [DecidableEq V] in
theorem necessary (v : Valid c M) (degEq : ∀ x, deg M x = d (c x)) :
    Quotas c (block c M) d := by
  refine ⟨block_sym c v, block_diag c v, ?_, ?_⟩
  · intro i j
    have h : block c M i j ≤ ∑ _x ∈ fiber c i, ∑ _y ∈ fiber c j, (1 : ℕ) :=
      sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ v.bound x y
    simpa using h
  · intro i
    rw [block_sum]
    calc
      _ = ∑ _x ∈ fiber c i, d i := sum_congr rfl fun x hx ↦ by
        rw [degEq, (in_fiber _ _ _).mp hx]
      _ = _ := by simp

omit [Fintype I] in
omit [Fintype V] in
theorem select_pairs (s t : Finset V) (u : Finset (V × V)) (sub : u ⊆ s ×ˢ t) :
    (∑ x ∈ s, ∑ y ∈ t, if (x, y) ∈ u then 1 else 0) = u.card := by
  rw [← sum_product' s t (fun x y ↦ if (x, y) ∈ u then (1 : ℕ) else 0)]
  have eq : (s ×ˢ t).filter (fun p ↦ p ∈ u) = u := by
    ext p
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨sub h, h⟩⟩
  change (∑ p ∈ s ×ˢ t, if p ∈ u then 1 else 0) = u.card
  rw [← sum_filter, eq]
  simp

omit [DecidableEq V] in
theorem seed (q : Quotas c e d) : ∃ M, Valid c M ∧ block c M = e := by
  classical
  have pairs (i j : I) : ∃ u ⊆ fiber c i ×ˢ fiber c j, u.card = e i j :=
    exists_subset_card_eq (by rw [card_product]; exact q.cap i j)
  choose U sub size using pairs
  let A := fun x y ↦ if (x, y) ∈ U (c x) (c y) then 1 else 0
  let N := fun x y ↦ if c x < c y then A x y else if c y < c x then A y x else 0
  have vn : Valid c N := by
    constructor
    · intro x y
      rcases lt_trichotomy (c x) (c y) with h | h | h
      · simp [N, h, not_lt_of_ge h.le]
      · simp [N, h]
      · simp [N, h, not_lt_of_ge h.le]
    · intro x y
      unfold N A
      split_ifs <;> decide
    · intro x y eq
      simp [N, eq]
  have sorted (i j : I) (ij : i < j) : block c N i j = e i j := by
    rw [← size i j, ← select_pairs _ _ _ (sub i j)]
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp [N, A, (in_fiber _ _ _).mp hx, (in_fiber _ _ _).mp hy, ij]
  refine ⟨N, vn, ?_⟩
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · exact sorted i j h
  · subst j
    exact (block_diag c vn i).trans (q.diag i).symm
  · rw [block_sym c vn, sorted j i h, q.sym]

omit [DecidableEq V] in
theorem realize_iff :
    Quotas c e d ↔ ∃ M, Valid c M ∧ block c M = e ∧ ∀ x, deg M x = d (c x) := by
  constructor
  · intro q
    obtain ⟨N, vn, bn⟩ := seed c e d q
    obtain ⟨M, v, b', g⟩ := balance vn d (by rw [bn]; exact q.total)
    exact ⟨M, v, b'.trans bn, g⟩
  · rintro ⟨M, v, rfl, g⟩
    exact necessary c d v g

theorem two_largest (b : I → ℕ) (m : ℕ) (total : ∑ i, b i = 2 * (m + 1))
    (bound : ∀ i, b i ≤ m + 1) :
    ∃ a z, a ≠ z ∧ 0 < b a ∧ 0 < b z ∧ ∀ i, i ≠ a → i ≠ z → b i ≤ m := by
  have ne : (univ : Finset I).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, sum_empty] at total
    omega
  obtain ⟨a, ha, maxa⟩ := exists_max_image _ b ne
  rw [← sum_erase_add _ _ ha] at total
  have apos := bound a
  let s := (univ : Finset I).erase a
  have pos : ∑ i ∈ s, b i ≠ 0 := by unfold s; omega
  have sn : s.Nonempty := by
    by_contra no
    exact pos (by rw [not_nonempty_iff_eq_empty.mp no, sum_empty])
  obtain ⟨z, hz, maxz⟩ := exists_max_image _ b sn
  have zp : 0 < b z := by
    by_contra no
    apply pos
    exact sum_eq_zero fun i hi ↦ by have := maxz i hi; omega
  refine ⟨a, z, Ne.symm (mem_erase.mp hz).1, zp.trans_le (maxa z (mem_univ _)), zp, ?_⟩
  intro i ia iz
  have iin : i ∈ s := mem_erase.mpr ⟨ia, mem_univ _⟩
  have ile := maxz i iin
  have zle := maxa z (mem_univ _)
  have rem := sum_erase_add s b hz
  have sub : ({i} : Finset I) ⊆ s.erase z := singleton_subset_iff.mpr (mem_erase.mpr ⟨iz, iin⟩)
  have hle := sum_le_sum_of_subset (f := b) sub
  rw [sum_singleton] at hle
  unfold s at *
  omega

/-- Pair the two largest demands until the total is zero. -/
theorem pair_demands (m : ℕ) (b : I → ℕ) (total : ∑ i, b i = 2 * m)
    (bound : ∀ i, b i ≤ m) :
    ∃ e : I → I → ℕ, (∀ i j, e i j = e j i) ∧ (∀ i, e i i = 0) ∧
      ∀ i, deg e i = b i := by
  induction m generalizing b with
  | zero =>
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun i ↦ by
      simp [deg, Nat.eq_zero_of_le_zero (bound i)]⟩
  | succ m ih =>
    obtain ⟨a, z, az, ha, hz, small⟩ := two_largest b m total bound
    let r := fun i ↦ b i - point a i - point z i
    have split (i) : r i + (point a i + point z i) = b i ∧ r i ≤ m := by
      have h := bound i
      by_cases ia : i = a
      · subst i
        simp [r, point, az]
        omega
      by_cases iz : i = z
      · subst i
        simp [r, point, ia]
        omega
      simp [r, point, ia, iz, small i ia iz]
    have rt : ∑ i, r i = 2 * m := by
      have s := sum_congr (s₁ := univ) rfl fun i _ ↦ (split i).1
      simp only [sum_add_distrib, point, sum_ite_eq', mem_univ, if_true] at s
      change (∑ i, r i) + (1 + 1) = ∑ i, b i at s
      rw [total] at s
      omega
    obtain ⟨e, sym, diag, row⟩ := ih r rt fun i ↦ (split i).2
    refine ⟨fun i j ↦ e i j + unit a z i j, ?_, ?_, ?_⟩
    · intro i j
      exact congrArg₂ (· + ·) (sym i j) (unit_sym a z i j)
    · intro i
      by_cases ia : i = a
      · subst i
        simp [diag, unit, point, az]
      simp [diag, unit, point, ia]
    · intro i
      unfold deg
      rw [sum_add_distrib]
      exact (congrArg₂ (· + ·) (row i) (unit_deg a z i)).trans (split i).1

omit [DecidableEq V] in
theorem quota_allocation (m : ℕ) (b : I → ℕ)
    (amount : ∀ i, b i = (fiber c i).card * d i)
    (total : ∑ i, b i = 2 * m) (bound : ∀ i, b i ≤ m)
    (cap : ∀ i j, i ≠ j → min (b i) (b j) ≤ (fiber c i).card * (fiber c j).card) :
    ∃ e, Quotas c e d := by
  obtain ⟨E, sym, diag, row⟩ := pair_demands m b total bound
  have le (i j : I) : E i j ≤ b i := by
    rw [← row i]
    have h := sum_le_sum_of_subset (f := E i) (subset_univ ({j} : Finset I))
    rwa [sum_singleton] at h
  refine ⟨E, sym, diag, ?_, fun i ↦ (row i).trans (amount i)⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [diag]
  exact (le_min (le i j) ((sym i j).trans_le (le j i))).trans (cap i j h)

/-- Add the class cliques to the realized off-diagonal matrix. -/
def deletion (v : Valid c M) : SimpleGraph V where
  Adj x y := M x y = 1 ∨ (c x = c y ∧ x ≠ y)
  symm := ⟨fun x y h ↦ h.elim (fun e ↦ Or.inl ((v.sym y x).trans e))
    (fun e ↦ Or.inr ⟨e.1.symm, Ne.symm e.2⟩)⟩
  loopless := ⟨fun x ↦ by simp [v.same x x rfl]⟩

instance decDeletion (v : Valid c M) : DecidableRel (deletion c v).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (M x y = 1 ∨ (c x = c y ∧ x ≠ y)))

omit [Fintype I] in
theorem degree_deletion (v : Valid c M) (x : V) :
    (deletion c v).degree x + 1 = (fiber c (c x)).card + deg M x := by
  have eq : (deletion c v).neighborFinset x = univ.filter (fun y ↦ (deletion c v).Adj x y) := by
    ext y
    simp
  have pieces (y : V) :
      (if (deletion c v).Adj x y then 1 else 0) + point x y =
        (if c y = c x then 1 else 0) + M x y := by
    change (if M x y = 1 ∨ (c x = c y ∧ x ≠ y) then 1 else 0) + point x y = _
    by_cases h : c x = c y
    · rw [v.same x y h]
      by_cases he : x = y <;> simp [point, h, he, eq_comm]
    · have xy : y ≠ x := fun e ↦ h (congrArg c e.symm)
      have := v.bound x y
      simp [point, h, Ne.symm h, xy]
      split <;> omega
  have sums := sum_congr (s₁ := univ) rfl fun y _ ↦ pieces y
  simp only [sum_add_distrib, point, sum_ite_eq', mem_univ, if_true] at sums
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_filter, fiber, card_filter]
  exact sums

theorem realize_graph (q : Quotas c e d) :
    ∃ (M : V → V → ℕ) (v : Valid c M), block c M = e ∧
      (∀ x, deg M x = d (c x)) ∧
      ∀ x, (deletion c v).degree x + 1 = (fiber c (c x)).card + d (c x) := by
  classical
  obtain ⟨N, v, h, g⟩ := (realize_iff c e d).mp q
  exact ⟨N, v, h, g, fun x ↦ by rw [degree_deletion, g]⟩

omit [Fintype I] in
theorem irregular (v : Valid c M) (label : I → ℕ) (inj : Function.Injective label)
    (eq : ∀ x, (deletion c v).degree x + 1 = label (c x)) :
    ∀ x y, (deletion c v)ᶜ.Adj x y →
      (deletion c v)ᶜ.degree x ≠ (deletion c v)ᶜ.degree y := by
  intro x y h he
  have hx := (deletion c v).degree_lt_card_verts x
  have hy := (deletion c v).degree_lt_card_verts y
  rw [SimpleGraph.degree_compl, SimpleGraph.degree_compl] at he
  have ce := inj ((eq x).symm.trans ((congrArg Nat.succ (show (deletion c v).degree x =
    (deletion c v).degree y by omega)).trans (eq y)))
  exact h.2 (Or.inr ⟨ce, h.1⟩)

/-- Direct bridge from the sufficient numerical hypotheses to a deletion graph. -/
theorem build (m : ℕ) (b label : I → ℕ) (inj : Function.Injective label)
    (labels : ∀ x, (fiber c (c x)).card + d (c x) = label (c x))
    (amount : ∀ i, b i = (fiber c i).card * d i)
    (total : ∑ i, b i = 2 * m) (bound : ∀ i, b i ≤ m)
    (cap : ∀ i j, i ≠ j → min (b i) (b j) ≤ (fiber c i).card * (fiber c j).card) :
    ∃ (M : V → V → ℕ) (v : Valid c M), (∀ x, deg M x = d (c x)) ∧
      (∀ x, (deletion c v).degree x + 1 = label (c x)) ∧
      ∀ x y, (deletion c v)ᶜ.Adj x y →
        (deletion c v)ᶜ.degree x ≠ (deletion c v)ᶜ.degree y := by
  obtain ⟨E, q⟩ := quota_allocation c d m b amount total bound cap
  obtain ⟨N, v, _, g, de⟩ := realize_graph c E d q
  have eq := fun x ↦ (de x).trans (labels x)
  exact ⟨N, v, g, eq, irregular c v label inj eq⟩

end P29.Balance
