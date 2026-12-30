import Link41

namespace P29.G41
open Finset Orbits Profiles Profiles.G41
open scoped Classical
noncomputable section
variable {n h t : ℕ}

/-- Schoolbook charge for one integer product and an addition of this product
to a running partial sum. The inputs are the two factors and the sum so far.
The full accumulator fits independently by branch_bits or numerator_width. -/
def macBits (x y z : ℕ) := W x * W y + (W x + W y + W z + 1)
theorem mac_bound {x y z b : ℕ} (hx : W x ≤ b) (hy : W y ≤ b) (hz : W z ≤ b) :
    macBits x y z ≤ b^2 + 3*b + 1 := by
  have := Nat.mul_le_mul hx hy
  unfold macBits
  rw [pow_two]
  omega

theorem cell_width {x : ℕ} (le : x ≤ 2^(M h)^2) : W x ≤ pitch n h :=
  width (by unfold pitch; omega) (le.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold pitch; omega)))

theorem fetch_bound (par : Params n h t) (r : Profile n h t)
    (q : Shapes (sizes r)) (ps : List (Pairs q)) (nd : ps.Nodup) (x : CycleLabels q → ℤ) :
    W (fetch (goal q (demands r)) (run (modulus q) (delta q) (goal q (demands r)) ps).1 x) ≤
      pitch n h := by
  unfold fetch
  split
  · exact circuit_width par r q ps nd _
  · apply cell_width; exact Nat.zero_le _

theorem update_bits (par : Params n h t) (r : Profile n h t)
    (q : Shapes (sizes r)) (p : Pairs q) (ps : List (Pairs q))
    (nd : (p :: ps).Nodup) (x : Grid (goal q (demands r)))
    (A : Finset ℕ) (sub : A ⊆ range (modulus q p + 1)) (k : ℕ) :
    let val := fun i : ℕ => fetch (goal q (demands r))
      (run (modulus q) (delta q) (goal q (demands r)) ps).1 (coord x - i • delta q p)
    macBits ((modulus q p).choose k) (val k) (∑ i ∈ A, (modulus q p).choose i * val i) ≤
      (pitch n h)^2 + 3*pitch n h + 1 := by
  have b := choices_bound q h (size_le par r) p
  have hm : modulus q p ≤ (M h)^2 := by
    change modulus q p + 1 ≤ h + 3 at b
    unfold M
    nlinarith
  apply mac_bound
  · exact cell_width ((choose_bits _ _).trans (Nat.pow_le_pow_right (by decide) hm))
  · exact fetch_bound par r q ps (List.nodup_cons.mp nd).2 _
  · exact cell_width ((branch_bits q _ p ps nd x A sub).trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left (numerical_mass par r) 2)))

theorem type_weight (par : Params n h t) (r : Profile n h t)
    (q : Shapes (sizes r)) :
    W (∏ i, multiplicity (q i)) ≤ pitch n h := by
  have hu := factorials (size_le par r)
  have hb : (∏ i, multiplicity (q i)) ≤ ∏ i, (sizes r i).factorial :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.div_le_self _ _)
  apply width (by unfold pitch; omega)
  apply (hb.trans hu).trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  have hm : W (h+2) ≤ W (h+3) :=
    width (by unfold W; omega) ((Nat.le_succ _).trans_lt (fits _))
  have := Nat.mul_le_mul hm (show Fintype.card (Point (sizes r)) ≤ M h from numerical_mass par r)
  unfold pitch
  omega

theorem weight_bits (par : Params n h t) (r : Profile n h t)
    (q : Shapes (sizes r)) (A : Finset (Shapes (sizes r))) :
    macBits (∏ i, multiplicity (q i)) (coefficient (demands r) q) (∑ i ∈ A, value i (demands r)) ≤
      (pitch n h)^2 + 3*pitch n h + 1 :=
  mac_bound (type_weight par r q) (cell_width ((coeff_bound q _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (numerical_mass par r) 2))))
    (numerator_width par r A)

/-- A polynomial allowance for scalar scans and short-code validation.
The last summand charges one check per array coordinate per code.
The separate indexCost covers a binary suffix table per profile. -/
def setup (n h : ℕ) :=
  (n+1)^2 + (h+1)^2 + (slots h).length * (n+1)

def indexCost (r : Profile n h t) :=
  ((orderedEdges r.val).length + 1) * Fintype.card (Box r) +
    (orderedEdges r.val).length * Fintype.card (Box r) * 2

def envelope (n h t : ℕ) :=
  setup n h + (total n h t).2 + ∑ r : Profile n h t, indexCost r

def indexCap (h : ℕ) := R h * (((M h)^2+1)*S h + (M h)^2*S h*2)
def fullCap (n h : ℕ) := (n+1)^2 + (h+1)^2 + R h*(n+1) + gateCap h + indexCap h

theorem envelope_le (p : Params n h t) :
    envelope n h t ≤ fullCap n h := by
  have e := sum_le_card_nsmul (univ : Finset (Profile n h t)) indexCost _
    (fun r _ => Nat.add_le_add (index_tables p r).1 (index_tables p r).2)
  rw [card_univ,smul_eq_mul] at e
  unfold envelope setup fullCap
  rw [slots_length]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (total_bound p))
    (e.trans (Nat.mul_le_mul_right _ (quadratic_list p)))

/-- A rectangular budget in scalar slots. Each slot allows polynomial
bookkeeping as well as its integer operation. This is a model, not ISA timing. -/
def overhead (n h : ℕ) := (n + M h + 3)^4
def capacity (n h : ℕ) := pitch n h + 10*W (n+M h+3)
def arithmetic (n h t : ℕ) := envelope n h t * overhead n h
def bitTime (n h t : ℕ) := arithmetic n h t * ((capacity n h)^2 + 3*capacity n h + 1)

theorem whole (p : Params n h t) :
    arithmetic n h t ≤ fullCap n h * overhead n h ∧
    bitTime n h t ≤ fullCap n h * overhead n h * ((capacity n h)^2 + 3*capacity n h + 1) :=
  have he := Nat.mul_le_mul_right (overhead n h) (envelope_le p)
  ⟨he,Nat.mul_le_mul_right _ he⟩

theorem input_bits (p : Params n h t) : W n ≤ W h * 2 ∧ n < 2^W n := by
  have hh := p.height
  refine ⟨width (by unfold W; omega) ?_,fits _⟩
  rw [pow_mul]
  exact (upper_n p).trans_lt (Nat.pow_lt_pow_left (fits _) (by decide))

end
end P29.G41

namespace P29.G41
open Profiles Profiles.G41
variable {n h t : ℕ}
theorem digit_lengths (p : Params n h t) (a b c d e : ℕ)
    (mem : (a,b,c,d,e) ∈ fromOrder n) :
    W a ≤ W h ∧ W b ≤ W h ∧ W c ≤ 1 ∧ W d ≤ 2 ∧ W e ≤ 1 := by
  have he := List.mem_toFinset.mpr mem
  rw [(code_image p).2] at he
  obtain ⟨r,_,er⟩ := Finset.mem_image.mp he
  generalize shortCode r = z at er
  simp only [digits,Prod.mk.injEq] at er
  have h1 := z.1.isLt
  have h2 := z.2.1.isLt
  have h3 := z.2.2.1.isLt
  have h4 := z.2.2.2.1.isLt
  have h5 := z.2.2.2.2.isLt
  have hp : 0 < W h := Nat.succ_pos _
  exact ⟨width hp ((show a ≤ h by omega).trans_lt (fits _)),
    width hp ((show b ≤ h by omega).trans_lt (fits _)),
    width (by decide) (by omega),width (by decide) (by omega),width (by decide) (by omega)⟩

theorem short_storage (p : Params n h t) :
    (fromOrder n).length * (2*W h+4) ≤ R h * (2*W h+4) := by
  rw [← List.toFinset_card_of_nodup (code_image p).1,← Fintype.card_coe,
    ← Fintype.card_congr (codeEquiv p)]
  exact Nat.mul_le_mul_right _ (quadratic_list p)

theorem big_index {a : ℕ} (p : Params n h t) (r : Profile n h t)
    (ha : (M h)^2 < W a) : ¬ a < L r.val := by
  intro lt
  have hb := rank_bits p r ⟨a,lt⟩
  have hw : W a ≤ (M h)^2 := width (by unfold M; positivity) hb
  omega

end P29.G41
