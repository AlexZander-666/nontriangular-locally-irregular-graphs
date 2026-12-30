import Cost41

namespace P29.G41
open Finset Orbits Profiles
open scoped Classical
noncomputable section

/-- Number of w-bit words occupied by an l-position mask, including l = 0. -/
def words (l w : ℕ) := (l+w-1)/w

theorem least_words {w : ℕ} (pos : 0 < w) (l k : ℕ) :
    words l w ≤ k ↔ l ≤ k*w := by
  unfold words
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

theorem words_mono {a b w : ℕ} (pos : 0 < w) (le : a ≤ b) :
    words a w ≤ words b w :=
  (least_words pos _ _).mpr (le.trans ((least_words pos _ _).mp le_rfl))

theorem mask_cover {α : Type*} [DecidableEq α] (A D : Finset α) (xs : List α)
    {w : ℕ} (pos : 0 < w) :
    Three.pack A xs < 2^(words xs.length w * w) ∧
    (Three.pack A xs &&& Three.pack D xs) < 2^(words xs.length w * w) :=
  have e := Nat.pow_le_pow_right (n := 2) (by decide)
    ((least_words pos xs.length _).mp le_rfl)
  ⟨(mask_bits _ _).trans_le e,(intersection_bits _ _ _).trans_le e⟩

def T3 (h m' : ℕ) := (h+2)^((m'+2)/3)

theorem visits {a b z T w : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hz : z ≤ T)
    (pos : 0 < w) :
    a*b + (a+b)*z ≤ 3*T^2 ∧ (a+b)*z ≤ 2*T^2 ∧
    a*b*words z w ≤ T^2*words T w ∧ a*b*z ≤ T^3 := by
  have h1 := Nat.mul_le_mul ha hb
  have h2 := Nat.mul_le_mul (Nat.add_le_add ha hb) hz
  refine ⟨by nlinarith,by nlinarith,?_,?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul h1 (words_mono pos hz)
  · rw [pow_succ,pow_two]
    exact Nat.mul_le_mul h1 hz

theorem join_exponent {h m' : ℕ} (le : m' ≤ M h) :
    (T3 h m')^3 ≤ 2^(W (h+2)*(M h+2)) := by
  unfold T3
  rw [← pow_mul,pow_mul 2]
  exact (Nat.pow_le_pow_left (fits _).le _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

theorem table_join {n h t : ℕ} {C : Type*} [DecidableEq C]
    (par : Params n h t) (r : Profile n h t)
    (G H : SimpleGraph (Point (sizes r))) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c d : Point (sizes r) → C)
    (sub : ∀ x y, d x = d y → x.1 = y.1)
    (pin : Point (sizes r) → Point (sizes r) → Prop)
    [DecidableRel pin] (p : Point (sizes r) → Three.Part)
    (f : Three.Row (Y := Point (sizes r)) p .fixed) (ns : List ℕ)
    (split : ∀ i, i ≠ .fixed → Fintype.card {x // p x = i} = Three.colorLoad i 0 ns)
    {w : ℕ} (hw : 0 < w) :
    let a := (Three.rows G H c d pin f .a).card
    let b := (Three.rows G H c d pin f .b).card
    let z := (Three.rows G H c d pin f .z).card
    let T := T3 h ns.sum
    a*b + (a+b)*z ≤ 3*T^2 ∧ (a+b)*z ≤ 2*T^2 ∧
    a*b*words z w ≤ T^2*words T w ∧ a*b*z ≤ T^3 := by
  have bd (i : Three.Part) (hi : i ≠ .fixed) :
      (Three.rows G H c d pin f i).card ≤ T3 h ns.sum :=
    Three.table_bound par r G H c d sub pin p f i hi ns (split i hi)
  exact visits (bd .a (by decide)) (bd .b (by decide)) (bd .z (by decide)) hw

/-- Binary indexing uses the active target box. All suffix layers may be kept. -/
abbrev Box {n h t : ℕ} (r : Profile n h t) :=
  (x : Point (sizes r)) → Fin (demands r x.1 + 1)

theorem box_bound {n h t : ℕ} (p : Params n h t) (r : Profile n h t) :
    Fintype.card (Box r) ≤ S h := by
  simp only [Box,Fintype.card_pi,Fintype.card_fin]
  have lt : ∀ c : Point (sizes r), demands r c.1 + 1 ≤ h+3 :=
    fun c => Nat.add_le_add_right (demand_le p r c.1) _
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun c _ => lt c)).trans ?_
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (by omega) (numerical_mass p r)

theorem index_tables {n h t : ℕ} (p : Params n h t) (r : Profile n h t) :
    ((orderedEdges r.val).length+1) * Fintype.card (Box r) ≤ ((M h)^2+1)*S h ∧
    (orderedEdges r.val).length * Fintype.card (Box r) * 2 ≤ (M h)^2*S h*2 := by
  have e := (edge_count r).trans (Nat.pow_le_pow_left
    (show Fintype.card (Point (sizes r)) ≤ M h from numerical_mass p r) 2)
  exact ⟨Nat.mul_le_mul (Nat.add_le_add_right e _) (box_bound p r),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul e (box_bound p r))⟩

end
end P29.G41
