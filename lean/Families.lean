import Orbits
import DP

/-! All cycle pairs share the same variable for a given cycle. A stable block
is a set of labelled edges in a pair of cyclic coordinate systems. -/

namespace P29.Orbits
open P29.DP
noncomputable section

variable {a b : ℕ} [NeZero a] [NeZero b]
abbrev Block (a b : ℕ) := {T : Set (Edge a b) // Stable T}

/-- Enumerate slots only to name the generators of the coefficient problem. -/
def nameSlots (a b : ℕ) [NeZero a] [NeZero b] : Fin (Nat.gcd a b) ≃ Slot a b :=
  letI := Fintype.ofFinite (Slot a b)
  (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
    (orbit_count (a := a) (b := b)))).symm

def makeBlock (a b : ℕ) [NeZero a] [NeZero b] :
    Finset (Fin (Nat.gcd a b)) ≃ Block a b :=
  Fintype.finsetEquivSet.trans ((Equiv.Set.congr (nameSlots a b)).trans blockEquiv)

theorem makeBlock_size (s : Finset (Fin (Nat.gcd a b))) :
    (slot '' (makeBlock a b s).val).ncard = s.card := by
  change (slot '' (slot ⁻¹' (nameSlots a b '' (↑s : Set _)))).ncard = s.card
  rw [Set.image_preimage_eq _ slot_surjective, Set.ncard_image_of_injective _
    (nameSlots a b).injective, Set.ncard_coe_finset]

variable {C P : Type*} (n : C → ℕ) (x y : P → C)

def mult (p : P) : ℕ := Nat.gcd (n (x p)) (n (y p))
abbrev Families := (p : P) → Block (n (x p)) (n (y p))
abbrev IndexSets := (p : P) → Finset (Fin (mult n x y p))
abbrev Labels := (p : P) × Fin (mult n x y p)

variable [∀ c, NeZero (n c)]

def makeFamily : IndexSets n x y ≃ Families n x y :=
  Equiv.piCongrRight fun p => makeBlock (n (x p)) (n (y p))

variable [Fintype P] [DecidableEq P]

def flatten : IndexSets n x y ≃ Finset (Labels n x y) where
  toFun S := Finset.univ.sigma S
  invFun U p := Finset.univ.filter fun t => (⟨p, t⟩ : Labels n x y) ∈ U
  left_inv S := funext fun p => Finset.ext fun t => by simp
  right_inv U := Finset.ext fun t => by simp

def labelBlocks : Finset (Labels n x y) ≃ Families n x y :=
  (flatten n x y).symm.trans (makeFamily n x y)

variable [DecidableEq C]

/-- The two summands count the actual selected edges incident to a vertex
on either side, with the same vertex coordinate used in every adjacent pair. -/
def incidentPair (T : Families n x y) (p : P) (c : C) (v : ZMod (n c)) : ℕ :=
  (if h : x p = c then
    Nat.card {e : Edge (n (x p)) (n (y p)) // e ∈ (T p).val ∧
      e.1 = cast (congrArg (fun i => ZMod (n i)) h.symm) v} else 0) +
  (if h : y p = c then
    Nat.card {e : Edge (n (x p)) (n (y p)) // e ∈ (T p).val ∧
      e.2 = cast (congrArg (fun i => ZMod (n i)) h.symm) v} else 0)

def pointDegree (T : Families n x y) (c : C) (v : ZMod (n c)) : ℕ :=
  ∑ p, incidentPair n x y T p c v

def Meets (d : C →₀ ℕ) (T : Families n x y) : Prop :=
  ∀ (c : C) (v : ZMod (n c)), pointDegree n x y T c v = d c

abbrev FixedFamily (d : C →₀ ℕ) := {T : Families n x y // Meets n x y d T}

def exponents (p : P) : C →₀ ℕ :=
  pairWeight (x p) (y p) (n (y p) / mult n x y p) (n (x p) / mult n x y p)

omit [Fintype P] [DecidableEq P] in
theorem incident_pair_count (S : IndexSets n x y) (p : P) (c : C) (v : ZMod (n c)) :
    incidentPair n x y (makeFamily n x y S) p c v = (S p).card * exponents n x y p c :=
  let T := makeFamily n x y S p
  let L := n (y p) / mult n x y p
  let R := n (x p) / mult n x y p
  have hl : ∀ w, Nat.card {e : Edge (n (x p)) (n (y p)) //
      e ∈ T.val ∧ e.1 = w} = (S p).card * L := fun w =>
    (block_contributions T w 0).1.trans <| congrArg (· * L) (makeBlock_size (S p))
  have hr : ∀ w, Nat.card {e : Edge (n (x p)) (n (y p)) //
      e ∈ T.val ∧ e.2 = w} = (S p).card * R := fun w =>
    (block_contributions T 0 w).2.trans <| congrArg (· * R) (makeBlock_size (S p))
  by
    simp only [incidentPair, hl, hr, exponents, pairWeight, Finsupp.add_apply,
      Finsupp.single_apply, Nat.mul_add, T, L, R]
    split_ifs <;> simp_all only [Nat.mul_zero]

def increment (z : Labels n x y) : C → ℤ := signed (exponents n x y z.1)

omit [DecidableEq P] in
theorem degree_equation (S : IndexSets n x y) (c : C) (v : ZMod (n c)) :
    (pointDegree n x y (makeFamily n x y S) c v : ℤ) =
      (∑ z ∈ Finset.univ.sigma S, increment n x y z) c := by
  simp only [pointDegree, incident_pair_count, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_sigma, Finset.sum_apply, increment, signed, Finset.sum_const, nsmul_eq_mul]

theorem meets_iff (S : IndexSets n x y) (d : C →₀ ℕ) :
    Meets n x y d (makeFamily n x y S) ↔
      ∑ z ∈ flatten n x y S, increment n x y z = signed d :=
  ⟨fun h => funext fun c => (degree_equation n x y S c 0).symm.trans <|
      congrArg Nat.cast (h c 0),
    fun h c v => Nat.cast_injective (R := ℤ) <|
      (degree_equation n x y S c v).trans (congrFun h c)⟩

def allLabels := (orbitLabels Finset.univ (mult n x y)).toList

omit [∀ c, NeZero (n c)] [DecidableEq C] in
theorem label_universe : (allLabels n x y).toFinset = Finset.univ := by
  rw [allLabels, Finset.toList_toFinset, orbitLabels, Finset.univ_sigma_univ]

/-- Feasible subsets of distinct labels are in bijection with the actual
stable blocks satisfying every per-vertex equation. -/
def fixedEquiv (d : C →₀ ℕ) :
    FixedFamily n x y d ≃ Choice (increment n x y) (allLabels n x y) (signed d) :=
  Equiv.subtypeEquiv ((makeFamily n x y).symm.trans (flatten n x y)) fun T => by
    let S := (makeFamily n x y).symm T
    change Meets n x y d T ↔ flatten n x y S ⊆ (allLabels n x y).toFinset ∧ _
    simpa only [S, Equiv.apply_symm_apply, label_universe, Finset.subset_univ,
      true_and, Equiv.trans_apply] using meets_iff n x y S d

variable [Fintype C]

def K (d : C →₀ ℕ) : ℕ :=
  MvPolynomial.coeff d
    (∏ p : P, (1 + MvPolynomial.X (x p) ^ (n (y p) / mult n x y p) *
      MvPolynomial.X (y p) ^ (n (x p) / mult n x y p) :
      MvPolynomial C ℕ) ^ mult n x y p)

theorem family_coeff (d : C →₀ ℕ) :
    Nat.card (FixedFamily n x y d) = K n x y d :=
  let hw := (orbitLabels Finset.univ (mult n x y)).nodup_toList
  let e := (fixedEquiv n x y d).trans
    (coding (increment n x y) (allLabels n x y) hw (signed d))
  (Nat.card_congr e).trans <| (Nat.card_fin _).trans <|
    orbit_coeff Finset.univ x y (n ∘ x) (n ∘ y) (mult n x y) d

section Ordered

variable {J : Type*} [LinearOrder J] (cls : C → J)

/-- Classes are ordered, so distinct cycles of the same length remain distinct
and a pair of different classes occurs in just one direction. -/
abbrev Cross := {q : C × C // cls q.1 < cls q.2}

def target (needs : J → ℕ) : C →₀ ℕ := Finsupp.equivFunOnFinite.symm (needs ∘ cls)

omit [DecidableEq C] [LinearOrder J] in
@[simp] theorem target_apply (needs : J → ℕ) (c : C) :
    target cls needs c = needs (cls c) := rfl

abbrev Realizations (needs : J → ℕ) :=
  FixedFamily n (fun p : Cross cls => p.val.1) (fun p => p.val.2) (target cls needs)

theorem fixed_family_coeff (needs : J → ℕ) :
    Nat.card (Realizations n cls needs) =
      MvPolynomial.coeff (target cls needs)
        (∏ p : Cross cls,
          (1 + MvPolynomial.X p.val.1 ^
              (n p.val.2 / Nat.gcd (n p.val.1) (n p.val.2)) *
              MvPolynomial.X p.val.2 ^
              (n p.val.1 / Nat.gcd (n p.val.1) (n p.val.2)) :
              MvPolynomial C ℕ) ^ Nat.gcd (n p.val.1) (n p.val.2)) :=
  family_coeff n (fun p : Cross cls => p.val.1) (fun p => p.val.2) (target cls needs)

end Ordered
end
end P29.Orbits
