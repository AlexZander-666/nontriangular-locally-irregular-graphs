import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Data.ZMod.QuotientGroup

/-! Classwise Burnside averaging for §6. Singleton cycles are included in each
partition. The common permutation of a class acts on every incident block. -/
namespace P29.Orbits
open Equiv MulAction
noncomputable section

variable {n : ℕ}

/-- Nontrivial parts, in the convention of mathlib's cycleType. -/
def reduced (p : Nat.Partition n) := p.parts.filter (2 ≤ ·)

theorem split_parts (p : Nat.Partition n) :
    ∃ k : ℕ, p.parts = reduced p + Multiset.replicate k 1 ∧
      (reduced p).sum + k = n :=
  let q := p.parts.filter fun a => ¬2 ≤ a
  have hq : q = Multiset.replicate q.card 1 := Multiset.eq_replicate_of_mem
    (fun a ha => Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.lt_of_not_ge (Multiset.mem_filter.mp ha).2))
      (p.parts_pos (Multiset.mem_filter.mp ha).1))
  have h : p.parts = reduced p + Multiset.replicate q.card 1 :=
    (Multiset.filter_add_not (2 ≤ ·) p.parts).symm.trans (congrArg (reduced p + ·) hq)
  ⟨q.card, h, by simpa only [h, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul, mul_one] using p.parts_sum⟩

theorem restore_parts (p : Nat.Partition n) :
    p.parts = reduced p + Multiset.replicate (n - (reduced p).sum) 1 :=
  let ⟨k, hk, he⟩ := split_parts p
  have ht : n - (reduced p).sum = k := Nat.sub_eq_of_eq_add
    (he.symm.trans (Nat.add_comm _ _))
  hk.trans (congrArg (fun z => reduced p + Multiset.replicate z 1) ht.symm)

theorem reduced_injective : Function.Injective (@reduced n) :=
  fun p q e => Nat.Partition.ext <| (restore_parts p).trans <|
    (congrArg (fun m : Multiset ℕ => m + Multiset.replicate (n - m.sum) 1) e).trans
      (restore_parts q).symm

def shape (σ : Perm (Fin n)) : Nat.Partition n :=
  ⟨σ.partition.parts, σ.partition.parts_pos, σ.partition.parts_sum.trans (Fintype.card_fin n)⟩

@[simp] theorem reduced_shape (σ : Perm (Fin n)) : reduced (shape σ) = σ.cycleType :=
  Perm.filter_parts_partition_eq_cycleType (σ := σ)

theorem valid_reduced (p : Nat.Partition n) :
    (reduced p).sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ reduced p, 2 ≤ a :=
  let ⟨k, _, he⟩ := split_parts p
  ⟨(Nat.le_add_right _ k).trans_eq (he.trans (Fintype.card_fin n).symm),
    fun _ ha => (Multiset.mem_filter.mp ha).2⟩

theorem shape_surjective : Function.Surjective (@shape n) :=
  fun p =>
    let ⟨σ, h⟩ := (Perm.exists_with_cycleType_iff (Fin n)).mpr (valid_reduced p)
    ⟨σ, reduced_injective ((reduced_shape σ).trans h)⟩

/-- The fixed points contribute (n - m.sum)! to the centralizer. -/
def weight (p : Nat.Partition n) : ℕ :=
  let m := reduced p
  n.factorial / ((n - m.sum).factorial *
    ∏ a ∈ m.toFinset, (a ^ m.count a * (m.count a).factorial))

theorem shape_weight (p : Nat.Partition n) :
    Fintype.card {σ : Perm (Fin n) // shape σ = p} = weight p :=
  calc
    _ = Fintype.card {σ : Perm (Fin n) // σ.cycleType = reduced p} :=
      Fintype.card_congr <| Equiv.subtypeEquivRight <| fun σ =>
        reduced_injective.eq_iff.symm.trans (by rw [reduced_shape])
    _ = weight p := by
      rw [Fintype.card_subtype, Perm.card_of_cycleType, if_pos (valid_reduced p),
        Fintype.card_fin, weight, Finset.prod_multiset_count, Nat.mul_assoc,
        ← Finset.prod_mul_distrib]

variable {J : Type*} (s : J → ℕ)

abbrev Gamma := (i : J) → Perm (Fin (s i))
abbrev Shapes := (i : J) → Nat.Partition (s i)
def profile (σ : Gamma s) : Shapes s := fun i => shape (σ i)

def rep (p : Shapes s) : Gamma s := fun i => Function.surjInv shape_surjective (p i)

@[simp] theorem profile_rep (p : Shapes s) : profile s (rep s p) = p :=
  funext fun i => Function.surjInv_eq shape_surjective (p i)

theorem profile_conjugate {σ τ : Gamma s} (h : profile s σ = profile s τ) :
    IsConj σ τ :=
  let ex : ∀ i, ∃ g, g * σ i * g⁻¹ = τ i := fun i =>
    isConj_iff.mp (Perm.isConj_of_cycleType_eq <|
      (reduced_shape (σ i)).symm.trans <|
        (congrArg reduced (congrFun h i)).trans (reduced_shape (τ i)))
  isConj_iff.mpr ⟨fun i => (ex i).choose, funext fun i => (ex i).choose_spec⟩

variable [Fintype J] [DecidableEq J]

theorem profile_weight (p : Shapes s) :
    Fintype.card {σ : Gamma s // profile s σ = p} = ∏ i, weight (p i) :=
  let e : {σ : Gamma s // profile s σ = p} ≃ ((i : J) → {σ // shape σ = p i}) :=
    (Equiv.subtypeEquivRight (p := fun σ : Gamma s => profile s σ = p)
      (q := fun σ => ∀ i, shape (σ i) = p i) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun i (σ : Perm (Fin (s i))) => shape σ = p i))
  calc
    _ = Fintype.card ((i : J) → {σ : Perm (Fin (s i)) // shape σ = p i}) := Fintype.card_congr e
    _ = ∏ i, Fintype.card {σ : Perm (Fin (s i)) // shape σ = p i} := Fintype.card_pi
    _ = _ := Finset.prod_congr rfl fun i _ => shape_weight (p i)

theorem group_card : Fintype.card (Gamma s) = ∏ i, (s i).factorial := by
  simp [Gamma, Fintype.card_pi, Fintype.card_perm]

variable (X : Type*) [MulAction (Gamma s) X]

def fixed (σ : Gamma s) := Nat.card (fixedBy X σ)

omit [Fintype J] [DecidableEq J] in
theorem fixed_conjugate {σ τ : Gamma s} (h : IsConj σ τ) :
    fixed s X σ = fixed s X τ :=
  let ⟨g, hg⟩ := isConj_iff.mp h
  Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm g) <| fun x => by
    simp only [← hg, Set.mem_ofPred_eq, fixedBy, MulAction.toPerm_apply,
      mul_smul, inv_smul_smul, (MulAction.injective g).eq_iff])

theorem grouped_fixed :
    ∑ σ : Gamma s, fixed s X σ =
      ∑ p : Shapes s, (∏ i, weight (p i)) * fixed s X (rep s p) :=
  calc
    _ = ∑ p : Shapes s, ∑ σ : {σ : Gamma s // profile s σ = p}, fixed s X σ.val :=
      (Fintype.sum_fiberwise (profile s) (fixed s X)).symm
    _ = _ := Finset.sum_congr rfl fun p _ =>
      (Finset.sum_const_nat (m := fixed s X (rep s p)) fun σ _ =>
        fixed_conjugate s X <| profile_conjugate s <|
          σ.property.trans (profile_rep s p).symm).trans
        (congrArg (· * fixed s X (rep s p))
          (Finset.card_univ.trans (profile_weight s p)))

variable [Finite X]

theorem weighted_sum :
    ∑ p : Shapes s, (∏ i, weight (p i)) * fixed s X (rep s p) =
      Nat.card (Quotient (orbitRel (Gamma s) X)) * ∏ i, (s i).factorial :=
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (Quotient (orbitRel (Gamma s) X))
  letI : ∀ g : Gamma s, Fintype (fixedBy X g) := fun g => Fintype.ofFinite _
  calc
    _ = ∑ σ : Gamma s, fixed s X σ := (grouped_fixed s X).symm
    _ = ∑ σ : Gamma s, Fintype.card (fixedBy X σ) :=
      Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card
    _ = _ := by
      rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Nat.card_eq_fintype_card, group_card]

/-- One row of formula (8), with any finite space of realizations. -/
theorem row_average :
    Nat.card (Quotient (orbitRel (Gamma s) X)) =
      (∑ p : Shapes s, (∏ i, weight (p i)) * fixed s X (rep s p)) /
        (∏ i, (s i).factorial) := by
  rw [weighted_sum, Nat.mul_div_cancel _ (Finset.prod_pos fun i _ => Nat.factorial_pos _)]

section Blocks

/-- Ordered endpoints belong to two distinct classes. -/
abbrev Edge (a b : ℕ) := ZMod a × ZMod b
def diagonal (a b : ℕ) := AddSubgroup.zmultiples ((1, 1) : Edge a b)
abbrev Slot (a b : ℕ) := Edge a b ⧸ diagonal a b

variable {a b : ℕ}
def slot : Edge a b →+ Slot a b := QuotientAddGroup.mk' (diagonal a b)

theorem slot_surjective : Function.Surjective (@slot a b) :=
  QuotientAddGroup.mk'_surjective (diagonal a b)

theorem same_slot (x y : Edge a b) :
    slot x = slot y ↔ ∃ k : ℤ, x + k • ((1, 1) : Edge a b) = y :=
  (QuotientAddGroup.eq (s := diagonal a b) (a := x) (b := y)).trans <|
    AddSubgroup.mem_zmultiples_iff.trans <| exists_congr fun _ => by
      rw [eq_neg_add_iff_add_eq]

theorem diagonal_card (a b : ℕ) :
    Nat.card (diagonal a b) = Nat.lcm a b := by
  rw [diagonal, Nat.card_zmultiples, Prod.addOrderOf_mk,
    ZMod.addOrderOf_one, ZMod.addOrderOf_one]

theorem edge_orbit_length (z : Slot a b) :
    Nat.card {x : Edge a b // slot x = z} = Nat.lcm a b :=
  let ⟨y, hy⟩ := slot_surjective z
  let h : ∀ x, x ∈ diagonal a b ↔ slot (y + x) = z :=
    fun x => by
      rw [← hy, map_add, add_eq_left]
      exact (QuotientAddGroup.eq_zero_iff (N := diagonal a b) x).symm
  let e : diagonal a b ≃ {x // slot x = z} := Equiv.subtypeEquiv (Equiv.addLeft y) h
  (Nat.card_congr e.symm).trans (diagonal_card a b)

variable [NeZero a] [NeZero b]

theorem orbit_count : Nat.card (Slot a b) = Nat.gcd a b :=
  Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (NeZero.pos a) (NeZero.pos b)) <| by
    rw [Nat.gcd_mul_lcm, ← diagonal_card, Slot,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,
      Edge, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- The number of incident edges at a specified vertex in one orbit. -/
abbrev atVertex {m : ℕ} (π : Edge a b →+ ZMod m) (x : ZMod m) (z : Slot a b) :=
  {e : Edge a b // slot e = z ∧ π e = x}

omit [NeZero a] [NeZero b] in
theorem atVertex_uniform {m : ℕ} (π : Edge a b →+ ZMod m)
    (hπ : π (1, 1) = 1) (x y : ZMod m) (z : Slot a b) :
    Nat.card (atVertex π x z) = Nat.card (atVertex π y z) :=
  let ⟨k, hk⟩ := ZMod.intCast_surjective (y - x)
  let d := k • ((1, 1) : Edge a b)
  have h₀ : slot d = 0 := (QuotientAddGroup.eq_zero_iff (N := diagonal a b) d).mpr
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩)
  have h₁ : π d = y - x := by rw [show d = _ from rfl, map_zsmul, hπ, zsmul_eq_mul, mul_one, hk]
  have h₂ : ∀ e, π e + (y - x) = y ↔ π e = x := fun e =>
    (congrArg (π e + (y - x) = ·) (add_sub_cancel x y).symm) ▸ add_left_inj _
  let e : atVertex π x z ≃ atVertex π y z :=
    Equiv.subtypeEquiv (Equiv.addRight d) (fun e => by
      change slot e = z ∧ π e = x ↔ slot (e + d) = z ∧ π (e + d) = y
      rw [map_add, map_add, h₀, h₁, add_zero, h₂])
  Nat.card_congr e

theorem atVertex_card {m : ℕ} [NeZero m] (π : Edge a b →+ ZMod m)
    (hπ : π (1, 1) = 1) (x : ZMod m) (z : Slot a b) :
    Nat.card (atVertex π x z) = Nat.lcm a b / m :=
  let f : {e : Edge a b // slot e = z} → ZMod m := fun e => π e.val
  have h : ∀ y, Nat.card {e // f e = y} = Nat.card (atVertex π x z) := fun y =>
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun e => slot e = z)
      (fun e => π e = y))).trans (atVertex_uniform π hπ y x z)
  Nat.eq_div_of_mul_eq_left (NeZero.ne _) <| calc
    _ = ∑ y : ZMod m, Nat.card {e // f e = y} := by
      rw [Finset.sum_const_nat (fun y _ => h y), Finset.card_univ, ZMod.card, mul_comm]
    _ = Nat.card (Σ y, {e // f e = y}) := Nat.card_sigma.symm
    _ = _ := (Nat.card_congr (Equiv.sigmaFiberEquiv f)).trans (edge_orbit_length z)

theorem left_card (x : ZMod a) (z : Slot a b) :
    Nat.card (atVertex (AddMonoidHom.fst _ _) x z) = b / Nat.gcd a b := by
  rw [atVertex_card _ rfl, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b),
    Nat.mul_div_cancel_left _ (NeZero.pos a)]

theorem right_card (y : ZMod b) (z : Slot a b) :
    Nat.card (atVertex (AddMonoidHom.snd _ _) y z) = a / Nat.gcd a b := by
  rw [atVertex_card _ rfl, Nat.lcm_eq_mul_div, Nat.mul_comm a b,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left a b), Nat.mul_div_cancel_left _ (NeZero.pos b)]

/-- A block fixed by applying the same one-step rotation at both endpoints. -/
def Stable (T : Set (Edge a b)) : Prop :=
  ∀ e : Edge a b, e ∈ T ↔ e + (1, 1) ∈ T

omit [NeZero a] [NeZero b] in
theorem stable_transport {T : Set (Edge a b)} (h : Stable T) (x : Edge a b) (k : ℤ) :
    x ∈ T ↔ x + k • ((1, 1) : Edge a b) ∈ T :=
  Int.induction_on (motive := fun j => x ∈ T ↔ x + j • ((1, 1) : Edge a b) ∈ T) k
    (by simp)
    (fun i ih => by
      rw [add_smul, one_smul, ← add_assoc, ← h, ← ih])
    (fun i ih => ih.trans <| by
      simpa only [sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel] using
        (h (x + (-↑i - 1 : ℤ) • ((1, 1) : Edge a b))).symm)

omit [NeZero a] [NeZero b] in
theorem stable_same_slot {T : Set (Edge a b)} (h : Stable T) {x y : Edge a b}
    (he : slot x = slot y) : x ∈ T ↔ y ∈ T :=
  let ⟨k, hk⟩ := (same_slot x y).mp he
  (stable_transport h x k).trans (by rw [hk])

omit [NeZero a] [NeZero b] in
theorem slot_step (e : Edge a b) : slot e = slot (e + (1, 1)) :=
  (same_slot _ _).mpr ⟨1, by rw [one_smul]⟩

omit [NeZero a] [NeZero b] in
def blockEquiv : Set (Slot a b) ≃ {T : Set (Edge a b) // Stable T} where
  toFun R := ⟨slot ⁻¹' R, fun e => Set.mem_preimage.trans <| by rw [Set.mem_preimage, slot_step e]⟩
  invFun T := slot '' T.val
  left_inv R := Set.image_preimage_eq R slot_surjective
  right_inv T := Subtype.ext <| Set.ext fun e =>
    ⟨fun ⟨x, hx, he⟩ => (stable_same_slot T.property he).mp hx,
      fun he => ⟨e, he, rfl⟩⟩

theorem block_choices (r : ℕ) :
    Nat.card {T : {T : Set (Edge a b) // Stable T} // (slot '' T.val).ncard = r} =
      (Nat.gcd a b).choose r :=
  letI := Fintype.ofFinite (Slot a b)
  let e : {U : Finset (Slot a b) // U.card = r} ≃
      {T : {T : Set (Edge a b) // Stable T} // (slot '' T.val).ncard = r} :=
    Equiv.subtypeEquiv (Fintype.finsetEquivSet.trans blockEquiv) fun U => by
      change U.card = r ↔ (slot '' (slot ⁻¹' (↑U : Set (Slot a b)))).ncard = r
      rw [Set.image_preimage_eq _ slot_surjective, Set.ncard_coe_finset]
  (Nat.card_congr e.symm).trans <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card,
      orbit_count]

omit [NeZero a] [NeZero b] in
def incidentEquiv {m : ℕ} (π : Edge a b →+ ZMod m) (x : ZMod m) (U : Set (Slot a b)) :
    {e : Edge a b // slot e ∈ U ∧ π e = x} ≃ (Σ z : U, atVertex π x z.val) where
  toFun e := ⟨⟨slot e.val, e.property.1⟩, ⟨e.val, rfl, e.property.2⟩⟩
  invFun := fun ⟨z, e⟩ => ⟨e.val, e.property.1.symm ▸ z.property, e.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun ⟨⟨z, hz⟩, ⟨e, he, hπ⟩⟩ => by cases he; rfl

theorem incident_total {m : ℕ} (π : Edge a b →+ ZMod m)
    (x : ZMod m) (U : Set (Slot a b)) (k : ℕ)
    (hk : ∀ z, Nat.card (atVertex π x z) = k) :
    Nat.card {e : Edge a b // slot e ∈ U ∧ π e = x} = U.ncard * k :=
  letI := Fintype.ofFinite U
  (Nat.card_congr (incidentEquiv π x U)).trans <| by
    rw [Nat.card_sigma, Finset.sum_const_nat (fun z _ => hk z.val), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem block_contributions (T : {T : Set (Edge a b) // Stable T})
    (x : ZMod a) (y : ZMod b) :
    Nat.card {e : Edge a b // e ∈ T.val ∧ e.1 = x} =
        (slot '' T.val).ncard * (b / Nat.gcd a b) ∧
    Nat.card {e : Edge a b // e ∈ T.val ∧ e.2 = y} =
        (slot '' T.val).ncard * (a / Nat.gcd a b) :=
  let U := blockEquiv.symm T
  have hT : T.val = slot ⁻¹' U := congrArg Subtype.val (blockEquiv.apply_symm_apply T).symm
  have h : ∀ e, e ∈ T.val ↔ slot e ∈ U := fun e => by rw [hT, Set.mem_preimage]
  ⟨(Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_left' (h e))).trans
      (incident_total (AddMonoidHom.fst _ _) x U _ (left_card x)),
    (Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_left' (h e))).trans
      (incident_total (AddMonoidHom.snd _ _) y U _ (right_card y))⟩

end Blocks

theorem weight_formula (p : Nat.Partition n) :
    weight p = n.factorial /
      (∏ a ∈ p.parts.toFinset, a ^ p.parts.count a * (p.parts.count a).factorial) :=
  let f := fun a => a ^ p.parts.count a * (p.parts.count a).factorial
  have h₁ : 1 ∉ (reduced p).toFinset := fun h =>
    absurd ((valid_reduced p).2 _ (Multiset.mem_toFinset.mp h)) (by decide)
  have h₂ : p.parts.count 1 = n - (reduced p).sum := by
    rw [restore_parts p, Multiset.count_add,
      Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr h₁),
      Multiset.count_replicate_self, zero_add]
  have hs : p.parts.toFinset ⊆ insert 1 (reduced p).toFinset :=
    fun a ha => Finset.mem_insert.mpr <| or_iff_not_imp_left.mpr fun hn =>
      let hm := Multiset.mem_toFinset.mp ha
      Multiset.mem_toFinset.mpr <| Multiset.mem_filter.mpr
        ⟨hm, Nat.succ_le_of_lt (lt_of_le_of_ne (p.parts_pos hm) (Ne.symm hn))⟩
  have hf : ∏ a ∈ p.parts.toFinset, f a = ∏ a ∈ insert 1 (reduced p).toFinset, f a :=
    Finset.prod_subset hs fun a _ ha => by
      simp [f, Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha)]
  have hg : ∏ a ∈ (reduced p).toFinset, f a =
      ∏ a ∈ (reduced p).toFinset, a ^ (reduced p).count a * ((reduced p).count a).factorial :=
    Finset.prod_congr rfl fun a ha => by
      rw [show (reduced p).count a = p.parts.count a from
        Multiset.count_filter_of_pos ((valid_reduced p).2 a (Multiset.mem_toFinset.mp ha))]
  have hone : f 1 = (n - (reduced p).sum).factorial := by simp [f, h₂]
  show weight p = n.factorial / (∏ a ∈ p.parts.toFinset, f a) from by
    rw [hf, Finset.prod_insert h₁, hone, hg, weight]

/-- Omitting permutations of full classes does not affect the orbit quotient
when their action is trivial. -/
theorem average_omit_trivial (H : Type*) [Group H] [MulAction (H × Gamma s) X]
    (h : ∀ (g : H × Gamma s) (x : X), g • x = g.2 • x) :
    Nat.card (Quotient (orbitRel (H × Gamma s) X)) =
      (∑ p : Shapes s, (∏ i, weight (p i)) * fixed s X (rep s p)) /
        (∏ i, (s i).factorial) :=
  let e : Quotient (orbitRel (H × Gamma s) X) ≃ Quotient (orbitRel (Gamma s) X) :=
    Quotient.congr (Equiv.refl X) fun _ y =>
      (orbitRel_apply.trans mem_orbit_iff).trans <|
        Iff.trans
          ⟨fun ⟨g, hg⟩ => ⟨g.2, (h g y).symm.trans hg⟩,
           fun ⟨g, hg⟩ => ⟨(1, g), (h (1, g) y).trans hg⟩⟩
          (orbitRel_apply.trans mem_orbit_iff).symm
  (Nat.card_congr e).trans (row_average s X)

/-- Formula (8) for the tagged disjoint union of row orbit spaces, allowing
the active classes and the spaces of realizations to vary with the row. -/
theorem rows_average {R : Type*} [Fintype R] {I : R → Type*}
    [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)] (sizes : ∀ r, I r → ℕ)
    (Y : R → Type*) [∀ r, Finite (Y r)] [∀ r, MulAction (Gamma (sizes r)) (Y r)] :
    Nat.card (Σ r, Quotient (orbitRel (Gamma (sizes r)) (Y r))) =
      ∑ r, (∑ p : Shapes (sizes r),
        (∏ i, weight (p i)) * fixed (sizes r) (Y r) (rep (sizes r) p)) /
        (∏ i, (sizes r i).factorial) :=
  Nat.card_sigma.trans <| Finset.sum_congr rfl fun r _ => row_average (sizes r) (Y r)

end
end P29.Orbits
