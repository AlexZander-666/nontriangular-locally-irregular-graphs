import Scan
import Ranking
import Three

/-! Independently enumerate finite simple graphs by a triangular mask. -/
namespace P29.Small

open SimpleGraph Finset

def index (i j : ℕ) : ℕ := max i j * (max i j - 1) / 2 + min i j

def edge (m i j : ℕ) : Bool := decide (i ≠ j) && m.testBit (index i j)

theorem edge_symm (m i j : ℕ) : edge m i j = edge m j i := by
  unfold edge index
  by_cases h : i = j
  · subst i; rfl
  · simp [h, Ne.symm h, max_comm i j, min_comm i j]

def graph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := edge m i j = true
  symm := ⟨fun i j h ↦ (edge_symm m i j) ▸ h⟩
  loopless := ⟨fun _ ↦ by simp [edge]⟩

noncomputable local instance (priority := 2100) classicalAdj {V : Type} [Fintype V] (G : SimpleGraph V) :
    DecidableRel G.Adj := decAdj G

def deg (n m : ℕ) (x : Fin n) : ℕ :=
  ∑ y : Fin n, if edge m x y then 1 else 0

def eligible (n m : ℕ) : Prop :=
  ∀ x y : Fin n, edge m x y = true → deg n m x ≠ deg n m y

instance eligibleDecision (n m : ℕ) : Decidable (eligible n m) := by unfold eligible; infer_instance

def twice (n m : ℕ) : ℕ := ∑ x : Fin n, deg n m x

def wins (n e m : ℕ) : Bool := decide (twice n m = 2*e) && decide (eligible n m)

def winners (n b e : ℕ) : List ℕ := (List.range (2^b)).filter (wins n e)

theorem deg_eq (n m : ℕ) (x : Fin n) : deg n m x = (graph n m).degree x := by
  unfold deg
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [mem_filter, mem_neighborFinset]
  exact and_iff_right (mem_univ _)

theorem twice_eq (n m : ℕ) : twice n m = 2 * (graph n m).edgeFinset.card := by
  simp only [twice, deg_eq, sum_degrees_eq_twice_card_edges]

theorem eligible_iff (n m : ℕ) : eligible n m ↔ Local (graph n m) := by
  simp only [eligible, Local, deg_eq]
  rfl

theorem wins_iff (n e m : ℕ) : wins n e m = true ↔
    Local (graph n m) ∧ (graph n m).edgeFinset.card = e := by
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq, eligible_iff, twice_eq]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> first | assumption | omega

structure Law (n b : ℕ) : Prop where
  bound : ∀ x y : Fin n, x < y → index x y < b
  unique : ∀ x y i j : Fin n, x < y → i < j → index x y = index i j → x = i ∧ y = j
  onto : ∀ k : Fin b, ∃ x y : Fin n, x < y ∧ index x y = k

theorem law3 : Law 3 3 := by constructor <;> decide +kernel
theorem law4 : Law 4 6 := by constructor <;> decide +kernel
theorem law5 : Law 5 10 := by constructor <;> decide +kernel

theorem encode_bits (f : ℕ → Bool) (b : ℕ) :
    ∃ m : Fin (2^b), ∀ i, i < b → m.val.testBit i = f i := by
  induction b with
  | zero => exact ⟨⟨0,by decide⟩,fun _ h ↦ False.elim (by omega)⟩
  | succ b ih =>
    obtain ⟨⟨m,hm⟩,he⟩ := ih
    have hl := Nat.testBit_lt_two_pow hm
    by_cases h : f b = true
    · refine ⟨⟨2^b+m,by rw [pow_succ]; omega⟩,fun i hi ↦ ?_⟩
      change (2^b+m).testBit i = f i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Nat.testBit_two_pow_add_gt hi m).trans (he i hi)
      · rw [Nat.testBit_two_pow_add_eq, hl,h]
        rfl
    · refine ⟨⟨m,by rw [pow_succ]; omega⟩,fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact he i hi
      · exact hl.trans (Bool.eq_false_iff.mpr h).symm

variable {n b e : ℕ}

theorem encode (l : Law n b) (G : SimpleGraph (Fin n)) :
    ∃ m : Fin (2^b), graph n m = G := by
  classical
  let f (k : ℕ) := decide (∃ x y : Fin n, x < y ∧ index x y = k ∧ G.Adj x y)
  obtain ⟨m,hm⟩ := encode_bits f b
  have hadj (x y : Fin n) (h : x < y) : (graph n m).Adj x y ↔ G.Adj x y := by
    change edge m x y = true ↔ _
    have hne : x.val ≠ y.val := (show x.val < y.val from h).ne
    simp only [edge, hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
      hm _ (l.bound x y h), f, decide_eq_true_eq]
    constructor
    · rintro ⟨i,j,hi,he,hg⟩
      obtain ⟨rfl,rfl⟩ := l.unique i j x y hi h he
      exact hg
    · exact fun hg ↦ ⟨x,y,h,rfl,hg⟩
  refine ⟨m,?_⟩
  ext x y
  rcases lt_trichotomy x y with h|rfl|h
  · exact hadj x y h
  · simp
  · rw [adj_comm, @adj_comm _ G]
    exact hadj y x h

theorem injective (l : Law n b) (m k : ℕ) (hm : m < 2^b) (hk : k < 2^b)
    (he : graph n m = graph n k) : m = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · obtain ⟨x,y,hxy,hidx⟩ := l.onto ⟨i,hi⟩
    have heq : (graph n m).Adj x y ↔ (graph n k).Adj x y := by rw [he]
    change edge m x y = true ↔ edge k x y = true at heq
    have hne : x.val ≠ y.val := (show x.val < y.val from hxy).ne
    change index x.val y.val = i at hidx
    simpa [edge,hne,hidx] using heq
  · have hx : 2^b ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hx), Nat.testBit_lt_two_pow (hk.trans_le hx)]

def Exact (n e : ℕ) : Prop := ∀ G : SimpleGraph (Fin n),
  MaximalLocal G ↔ Local G ∧ G.edgeFinset.card = e

theorem exact3 : Exact 3 2 := by
  have lim : ∀ m : Fin 8, eligible 3 m → twice 3 m ≤ 4 := by decide +kernel
  have hex : Local (graph 3 3) ∧ (graph 3 3).edgeFinset.card = 2 :=
    (wins_iff 3 2 3).mp (by decide +kernel)
  have bound (G : SimpleGraph (Fin 3)) (hg : Local G) : G.edgeFinset.card ≤ 2 := by
    obtain ⟨m,rfl⟩ := encode law3 G
    have h := lim m ((eligible_iff 3 m).mpr hg)
    rw [twice_eq] at h
    omega
  intro G
  exact ⟨fun h ↦ ⟨h.1, le_antisymm (bound G h.1) (hex.2 ▸ h.2 _ hex.1)⟩,
    fun h ↦ ⟨h.1, fun F hf ↦ (bound F hf).trans_eq h.2.symm⟩⟩

theorem param4 : Params 4 3 1 := by constructor <;> decide +kernel
theorem param5 : Params 5 3 2 := by constructor <;> decide +kernel

theorem exact4 : Exact 4 3 := by
  have he : target 3 1 = 3 := by
    rw [target, ← Scan.answer_eq (by decide) (by decide)]
    decide +kernel
  intro G
  rw [max_iff param4, he]
  exact and_congr_right fun _ ↦ by rw [show Nat.choose 4 2 = 6 by decide]; omega

theorem exact5 : Exact 5 6 := by
  have he : target 3 2 = 4 := by
    rw [target, ← Scan.answer_eq (by decide) (by decide)]
    decide +kernel
  intro G
  rw [max_iff param5, he]
  exact and_congr_right fun _ ↦ by rw [show Nat.choose 5 2 = 10 by decide]; omega

theorem selected (hx : Exact n e) (m : ℕ) :
    m ∈ winners n b e ↔ m < 2^b ∧ MaximalLocal (graph n m) := by
  rw [winners, List.mem_filter, List.mem_range, wins_iff, hx]

theorem exhaust (l : Law n b) (hx : Exact n e) (G : SimpleGraph (Fin n)) :
    MaximalLocal G ↔ ∃! m, m ∈ winners n b e ∧ graph n m = G := by
  constructor
  · intro h
    obtain ⟨m,he⟩ := encode l G
    subst G
    refine ⟨m, ⟨(selected hx _).mpr ⟨m.isLt, h⟩, rfl⟩, ?_⟩
    exact fun k hk ↦ injective l _ _ ((selected hx _).mp hk.1).1 m.isLt hk.2
  · rintro ⟨m,⟨hm,rfl⟩,_⟩
    exact ((selected hx m).mp hm).2

end P29.Small
