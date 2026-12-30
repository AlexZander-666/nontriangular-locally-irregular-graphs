import WidthCost

/-! A dense arithmetic circuit for the grouped coefficient.
Each layer reads the preceding layer by reference. No recursive re-evaluation
of a saved cell is charged or required. The second projection counts the
multiply-add slots, including empty or infeasible branches. -/
namespace P29.G41
open Finset Orbits
open scoped Classical
noncomputable section
variable {P V : Type*} [Fintype V] (g : P → ℕ) (u : P → V → ℤ)

abbrev Label (g : P → ℕ) := (p : P) × Fin (g p)
def group (p : P) : List (Label g) := (List.finRange (g p)).map (Sigma.mk p)
def inc (z : Label g) := u z.1

theorem group_len (p : P) : (group g p).length = g p := by simp [group]
theorem in_group (z : Label g) (p : P) : z ∈ group g p ↔ z.1 = p := by
  rcases z with ⟨q,j⟩
  simp only [group,List.mem_map,List.mem_finRange,true_and]
  exact ⟨fun ⟨_,e⟩ => (congrArg Sigma.fst e).symm,by rintro rfl; exact ⟨_,rfl⟩⟩

theorem in_list (z : Label g) (ps : List P) :
    z ∈ ps.flatMap (group g) ↔ z.1 ∈ ps := by
  simp [List.mem_flatMap,in_group]

theorem distinct (ps : List P) (nd : ps.Nodup) : (ps.flatMap (group g)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.Nodup.map (fun i j e => eq_of_heq (Sigma.mk.inj e).2)
      (List.nodup_finRange _),ih nd',?_⟩
    intro z hz y hy eq
    subst y
    exact no (((in_group g z p).mp hz) ▸ ((in_list g z ps).mp hy))

abbrev Grid (d : V → ℕ) := (v : V) → Fin (d v + 1)
def coord {d : V → ℕ} (r : Grid d) (v : V) : ℤ := (r v).val
def topCell (d : V → ℕ) : Grid d := fun v => ⟨d v,Nat.lt_succ_self _⟩

def fetch (d : V → ℕ) (a : Grid d → ℕ) (r : V → ℤ) :=
  if h : ∀ v, 0 ≤ r v ∧ r v ≤ (d v : ℤ) then
    a (fun v => ⟨(r v).toNat,by have := h v; omega⟩)
  else 0

def layer (d : V → ℕ) (p : P) (a : Grid d → ℕ) (r : Grid d) :=
  ∑ k ∈ range (g p + 1), (g p).choose k * fetch d a (coord r - k • u p)

variable [DecidableEq V]
def run (d : V → ℕ) : List P → (Grid d → ℕ) × ℕ
  | [] => (fun r => if coord r = 0 then 1 else 0, 0)
  | p :: ps =>
    let prev := run d ps
    (layer g u d p prev.1, prev.2 + Fintype.card (Grid d) * (g p + 1))

omit [DecidableEq V] in
theorem fetch_exact (d : V → ℕ) (pos : ∀ p v, 0 ≤ u p v) (es : List (Label g))
    (a : Grid d → ℕ) (ok : ∀ r, a r = DP.count (inc g u) es (coord r))
    (w : V → ℤ) (le : ∀ v, w v ≤ (d v : ℤ)) :
    fetch d a w = DP.count (inc g u) es w := by
  unfold fetch
  split
  · rename_i h
    rw [ok]
    congr 1
    funext v
    exact Int.toNat_of_nonneg (h v).1
  · rename_i h
    have bad : ∃ v, w v < 0 := by
      by_contra! notbad
      exact h (fun v => ⟨notbad v,le v⟩)
    obtain ⟨v,hv⟩ := bad
    exact (DP.negative_zero (w := inc g u) (fun z => pos z.1) v hv).symm

theorem run_exact (d : V → ℕ) (pos : ∀ p v, 0 ≤ u p v) (ps : List P) (r : Grid d) :
    (run g u d ps).1 r = DP.count (inc g u) (ps.flatMap (group g)) (coord r) := by
  induction ps generalizing r with
  | nil => rw [run,List.flatMap_nil,DP.count_nil]
  | cons p ps ih =>
    have same : ∀ z ∈ group g p, inc g u z = u p := fun z hz =>
      congrArg u ((in_group g z p).mp hz)
    rw [List.flatMap_cons,DP.grouped_step _ _ _ _ _ same,group_len,run]
    dsimp only [layer]
    apply sum_congr rfl
    intro k _
    apply congrArg ((g p).choose k * ·)
    apply fetch_exact _ _ _ pos _ _ ih
    intro v
    change (coord r v - (k • u p) v) ≤ _
    have hp : 0 ≤ (k • u p) v := (nsmul_nonneg (show 0 ≤ u p from pos p) k) v
    have hv := (r v).isLt
    unfold coord
    omega

theorem slots_eq (d : V → ℕ) (ps : List P) :
    (run g u d ps).2 = Fintype.card (Grid d) * ((ps.flatMap (group g)).length + ps.length) := by
  induction ps with
  | nil => simp [run]
  | cons p ps ih =>
    rw [run,List.flatMap_cons,List.length_append,group_len,List.length_cons]
    dsimp only
    rw [ih]
    ring

variable [Fintype P]
theorem cover : ((univ : Finset P).toList.flatMap (group g)).toFinset = univ := by
  ext z
  simp only [List.mem_toFinset,in_list,mem_toList,mem_univ]

theorem count_slots (d : V → ℕ) :
    (run g u d univ.toList).2 = Fintype.card (Grid d) *
      (Fintype.card (Label g) + Fintype.card P) := by
  rw [slots_eq,← List.toFinset_card_of_nodup (distinct g _ (nodup_toList _)),cover,
    length_toList,card_univ,card_univ]

theorem sub_length (ps : List P) (nd : ps.Nodup) :
    (ps.flatMap (group g)).length ≤ Fintype.card (Label g) := by
  rw [← List.toFinset_card_of_nodup (distinct g _ nd)]
  exact card_le_univ _

variable {J : Type*} [LinearOrder J] [Fintype J] {s : J → ℕ} (q : Shapes s)
def modulus (p : Pairs q) := Nat.gcd (labelLength q p.val.1) (labelLength q p.val.2)
def delta (p : Pairs q) := DP.signed
  (exponents (labelLength q) (fun p : Pairs q => p.val.1) (fun p => p.val.2) p)
def goal (needs : J → ℕ) (c : CycleLabels q) := needs c.1
def circuit (needs : J → ℕ) :=
  run (modulus q) (delta q) (goal q needs) univ.toList

omit [Fintype J] in
theorem positive (p : Pairs q) (v : CycleLabels q) : 0 ≤ delta q p v :=
  Int.natCast_nonneg _

theorem result (needs : J → ℕ) :
    (circuit q needs).1 (topCell (goal q needs)) = coefficient needs q := by
  unfold circuit coefficient
  rw [run_exact _ _ _ (positive q),← trimmed_K]
  rw [DP.trimmed_target (w := increment (labelLength q) (fun p : Pairs q => p.val.1) (fun p => p.val.2)) (fun _ _ => Int.natCast_nonneg _)]
  rw [DP.count_eq_card (distinct _ _ (nodup_toList _)),
      DP.count_eq_card (show (allLabels (labelLength q) (fun p : Pairs q => p.val.1)
        (fun p => p.val.2)).Nodup from nodup_toList _)]
  unfold DP.feasible
  rw [cover,label_universe]
  rfl

theorem saved_bits (needs : J → ℕ) (ps : List (Pairs q)) (nd : ps.Nodup)
    (r : Grid (goal q needs)) :
    (run (modulus q) (delta q) (goal q needs) ps).1 r ≤ 2^((Fintype.card (Point s))^2) := by
  rw [run_exact _ _ _ (positive q)]
  exact (subset_bits _ _ _).trans (Nat.pow_le_pow_right (by decide)
    ((sub_length _ _ nd).trans (label_bound q)))

theorem grid_formula (d : V → ℕ) : Fintype.card (Grid d) = ∏ v, (d v + 1) := by
  simp only [Grid,Fintype.card_pi,Fintype.card_fin]

theorem transition_bound (needs : J → ℕ) (h : ℕ) (bd : ∀ i, needs i ≤ h+2) :
    (circuit q needs).2 ≤ (h+3)^Fintype.card (Point s) * (2*(Fintype.card (Point s))^2) := by
  unfold circuit
  rw [count_slots]
  conv_rhs => rhs; rw [two_mul]
  apply Nat.mul_le_mul
  · rw [grid_formula]
    have lt : ∀ c, goal q needs c + 1 ≤ h+3 := fun c => Nat.add_le_add_right (bd c.1) _
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun c _ => lt c)).trans ?_
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right (by omega) (cycles_bound q)
  · apply Nat.add_le_add
    · exact label_bound q
    · exact factors_bound q

end
end P29.G41
