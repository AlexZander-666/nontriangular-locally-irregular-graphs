import Layers41

namespace P29.G41
open Finset Orbits Profiles
open scoped Classical
noncomputable section

variable {J : Type*} [LinearOrder J] [Fintype J] {s : J → ℕ}
variable {n h t : ℕ}

/-- Charge one initialisation per cell, two integer operations for each
branch (even a zero), then one multiply and one add for the type. -/
def gates (q : Shapes s) (d : J → ℕ) :=
  (∏ c : CycleLabels q, (goal q d c + 1)) + 2 * (circuit q d).2 + 2

def value (q : Shapes s) (d : J → ℕ) :=
  (∏ i, multiplicity (q i)) * (circuit q d).1 (topCell (goal q d))

def perRow (r : Profile n h t) : ℕ × ℕ :=
  ((∑ q : Shapes (sizes r), value q (demands r)) / (∏ i, (sizes r i).factorial),
    (∑ q : Shapes (sizes r), gates q (demands r)) + 2)

def total (n h t : ℕ) : ℕ × ℕ :=
  (∑ r : Profile n h t, (perRow r).1, ∑ r : Profile n h t, (perRow r).2)

def typeCap (h : ℕ) := S h + 2 * (S h * (2*(M h)^2)) + 2
def gateCap (h : ℕ) := R h * (2^M h * typeCap h + 2)

/-- Type totals are divided exactly once and added, including impossible rows. -/
theorem exact_total (p : Params n h t) : (total n h t).1 = N n := by
  rw [active_count p]
  unfold total
  dsimp only [perRow,term,partitionSum,value]
  apply sum_congr rfl
  intro r _
  simp only [result]
  rfl

theorem type_bound (p : Params n h t) (r : Profile n h t) (q : Shapes (sizes r)) :
    gates q (demands r) ≤ typeCap h := by
  have mp : Fintype.card (Point (sizes r)) ≤ M h := numerical_mass p r
  have ca : (h+3)^Fintype.card (Point (sizes r)) ≤ S h :=
    Nat.pow_le_pow_right (by omega) mp
  have cells : (∏ c : CycleLabels q, (goal q (demands r) c + 1)) ≤ S h := by
    have lt : ∀ c, goal q (demands r) c + 1 ≤ h+3 :=
      fun c => Nat.add_le_add_right (demand_le p r c.1) _
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun c _ => lt c)).trans ?_
    rw [prod_const,card_univ]
    exact (Nat.pow_le_pow_right (by omega) (cycles_bound q)).trans ca
  have steps := (transition_bound q _ _ (demand_le p r)).trans
    (Nat.mul_le_mul ca (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left mp 2)))
  unfold gates typeCap
  omega

theorem same_card {X : Type*} (i j : Fintype X) : @Fintype.card X i = @Fintype.card X j := by
  rw [Subsingleton.elim i j]

theorem row_bound (p : Params n h t) (r : Profile n h t) :
    (perRow r).2 ≤ 2^M h * typeCap h + 2 := by
  have hu := sum_le_card_nsmul univ _ _ (fun q _ => type_bound p r q)
  rw [smul_eq_mul,card_univ] at hu
  have nb := (shape_bound (sizes r)).trans (Nat.pow_le_pow_right (by decide)
    (show Fintype.card (Point (sizes r)) ≤ M h from numerical_mass p r))
  dsimp only [perRow]
  apply Nat.add_le_add_right
  apply hu.trans
  apply Nat.mul_le_mul_right
  refine le_trans (le_of_eq ?_) nb
  exact same_card _ _

theorem total_bound (p : Params n h t) : (total n h t).2 ≤ gateCap h := by
  have hu := sum_le_card_nsmul univ _ _ (fun r _ => row_bound p r)
  rw [smul_eq_mul,card_univ] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (quadratic_list p))

/-- Fixed-width schoolbook bit accounting. The mask word size is separate. -/
def pitch (n h : ℕ) := B n h + W (h+3)*M h + (M h)^2 + 1
def gateBits (n h t : ℕ) := (total n h t).2 * (pitch n h)^2

theorem circuit_width (p : Params n h t) (r : Profile n h t)
    (q : Shapes (sizes r)) (ps : List (Pairs q)) (nd : ps.Nodup)
    (x : Grid (goal q (demands r))) :
    W ((run (modulus q) (delta q) (goal q (demands r)) ps).1 x) ≤ pitch n h := by
  have hu := (saved_bits q _ ps nd x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (show Fintype.card (Point (sizes r)) ≤ M h from numerical_mass p r) 2))
  exact width (by unfold pitch; omega)
    (hu.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold pitch; omega)))

theorem numerator_width (p : Params n h t) (r : Profile n h t) (A : Finset (Shapes (sizes r))) :
    W (∑ q ∈ A, value q (demands r)) ≤ pitch n h := by
  simp only [value,result]
  have mp : Fintype.card (Point (sizes r)) ≤ M h := numerical_mass p r
  have hu := partial_numerator _ (demands r) (size_le p r) A
  apply width (by unfold pitch; omega)
  refine hu.trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
  have x := Nat.pow_le_pow_left mp 2
  have hm : W (h+2) ≤ W (h+3) :=
    width (by unfold W; omega) ((Nat.le_succ _).trans_lt (fits _))
  have y := Nat.mul_le_mul hm mp
  unfold pitch
  omega

theorem address_width (h : ℕ) : S h ≤ 2^(W (h+3)*M h) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (fits _).le _

theorem code_width (h : ℕ) : R h ≤ 2^(4+2*W (h+1)) := by
  rw [pow_add,mul_comm 2 (W _),pow_mul]
  exact Nat.mul_le_mul (by decide : 12 ≤ 2^4) (Nat.pow_le_pow_left (fits _).le _)

theorem gate_envelope (h : ℕ) :
    gateCap h ≤ 2^(4 + 2*W (h+1) + M h + W (h+3)*M h) * (5 + 4*(M h)^2) := by
  have one : 1 ≤ S h := Nat.one_le_pow _ _ (by omega)
  have two : 1 ≤ 2^M h := Nat.one_le_pow _ _ (by decide)
  have t : typeCap h ≤ S h * (3 + 4*(M h)^2) := by
    unfold typeCap
    nlinarith
  have o : 1 ≤ 2^M h * S h := Nat.mul_pos two one
  have aux : 2^M h * typeCap h + 2 ≤ (2^M h * S h) * (5 + 4*(M h)^2) := by
    have := Nat.mul_le_mul_left (2^M h) t
    nlinarith
  unfold gateCap
  rw [pow_add,pow_add]
  refine (Nat.mul_le_mul (code_width h) aux).trans ?_
  have ha := Nat.mul_le_mul_right (5+4*(M h)^2)
    (Nat.mul_le_mul_left (2^(4+2*W (h+1))*2^M h) (address_width h))
  exact le_trans (le_of_eq (by ring)) ha

theorem count_and_cost (p : Params n h t) :
    (total n h t).1 = N n ∧ (total n h t).2 ≤ gateCap h ∧
    gateBits n h t ≤ 2^(4+2*W (h+1)+M h+W (h+3)*M h) *
      (5+4*(M h)^2) * (pitch n h)^2 :=
  ⟨exact_total p,total_bound p,Nat.mul_le_mul_right _
    ((total_bound p).trans (gate_envelope h))⟩

end
end P29.G41
