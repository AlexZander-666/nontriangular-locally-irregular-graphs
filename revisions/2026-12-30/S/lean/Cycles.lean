import Row

namespace P29.Orbits
open Equiv Equiv.Perm
noncomputable section

variable {m : ℕ} (σ : Perm (Fin m))

abbrev Pieces := (↥σ.cycleFactorsFinset) ⊕ (Function.fixedPoints σ)

def spanCycle : Pieces σ → ℕ
  | .inl c => orderOf c.val
  | .inr _ => 1

instance span_nonzero (c : Pieces σ) : NeZero (spanCycle σ c) :=
  ⟨Sum.rec (motive := fun c => spanCycle σ c ≠ 0)
    (fun p => (orderOf_pos p.val).ne') (fun _ => Nat.one_ne_zero) c⟩

theorem span_support (c : ↥σ.cycleFactorsFinset) :
    spanCycle σ (.inl c) = c.val.support.card :=
  (mem_cycleFactorsFinset_iff.mp c.property).1.orderOf

theorem span_fixed (c : Function.fixedPoints σ) : spanCycle σ (.inr c) = 1 := rfl

theorem pieces_count (k : ℕ) :
    (Finset.univ.filter (fun c => spanCycle σ c = k)).card =
      (shape σ).parts.count k := by
  simp only [Finset.card_filter, Pieces, Fintype.sum_sum_type, shape, parts_partition,
    Multiset.count_add, Multiset.count_replicate, CycleType.count_def, Fintype.card_subtype (fun c : ↥σ.cycleFactorsFinset => c.val.support.card = k)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun c _ => ?_)) ?_
  · rw [span_support]
  · change (∑ _ : Function.fixedPoints σ, if 1 = k then 1 else 0) = _
    by_cases h : 1 = k
    · rw [if_pos h, if_pos h, Finset.sum_const, Finset.card_univ,
        card_fixedPoints, sum_cycleType, smul_eq_mul, mul_one]
    · rw [if_neg h, if_neg h, Finset.sum_const_zero]

theorem pieces_parts :
    Finset.univ.val.map (spanCycle σ) = (shape σ).parts :=
  Multiset.ext.mpr fun k => by
    rw [Multiset.count_map, ← pieces_count]
    simp only [Finset.card, Finset.filter_val, eq_comm]

theorem pieces_card :
    Fintype.card (Σ c : Pieces σ, ZMod (spanCycle σ c)) = Fintype.card (Fin m) := by
  simp only [Fintype.card_sigma, ZMod.card, Finset.sum_eq_multiset_sum, pieces_parts,
    Nat.Partition.parts_sum, Fintype.card_fin]

def zValEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun i := i.val
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := Fin.ext <| (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt)

def onSupport (p : ↥σ.cycleFactorsFinset) :
    ZMod (spanCycle σ (.inl p)) ≃ p.val.support :=
  ((zValEquiv (spanCycle σ (.inl p))).trans (finEquivZPowers (isOfFinOrder_of_finite p.val))).trans
    (mem_cycleFactorsFinset_iff.mp p.property).1.zpowersEquivSupport

theorem onSupport_succ (p : ↥σ.cycleFactorsFinset) (z : ZMod (spanCycle σ (.inl p))) :
    (onSupport σ p (z + 1)).val = σ (onSupport σ p z).val :=
  let x := Classical.choose (mem_cycleFactorsFinset_iff.mp p.property).1
  have hz : z + 1 = ((z.val + 1 : ℕ) : ZMod (spanCycle σ (.inl p))) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hp : p.val ^ (z + 1).val = p.val * p.val ^ z.val := by
    rw [hz, ZMod.val_natCast]
    exact (pow_mod_orderOf p.val (z.val + 1)).trans (pow_succ' _ _)
  (show (p.val ^ (z + 1).val) x = p.val ((p.val ^ z.val) x) from
    congrArg (fun q : Perm _ => q x) hp).trans <|
      (mem_cycleFactorsFinset_iff.mp p.property).2 _ (onSupport σ p z).property

def locate : (c : Pieces σ) → ZMod (spanCycle σ c) → Fin m
  | .inl p, z => (onSupport σ p z).val
  | .inr q, _ => q.val

theorem locate_succ : ∀ (c : Pieces σ) (z : ZMod (spanCycle σ c)),
    locate σ c (z + 1) = σ (locate σ c z)
  | .inl p, z => onSupport_succ σ p z
  | .inr q, _ => q.property.symm

theorem locate_surj : Function.Surjective (fun w : Σ c, ZMod (spanCycle σ c) =>
    locate σ w.1 w.2) :=
  fun x => if h : σ x = x then
    ⟨⟨.inr ⟨x, h⟩, 0⟩, rfl⟩
  else
    let ⟨c, hc, hx⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp (mem_support.mpr h)
    let ⟨z, hz⟩ := (onSupport σ ⟨c, hc⟩).surjective ⟨x, hx⟩
    ⟨⟨.inl ⟨c, hc⟩, z⟩, congrArg Subtype.val hz⟩

def cycleEquiv : (Σ c : Pieces σ, ZMod (spanCycle σ c)) ≃ Fin m :=
  Equiv.ofBijective _ <| (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨locate_surj σ, pieces_card σ⟩

variable {J : Type*} {s : J → ℕ} (g : Gamma s)

abbrev Cycles := (i : J) × Pieces (g i)
abbrev belongs (c : Cycles g) := c.1
def duration (c : Cycles g) := spanCycle (g c.1) c.2

instance duration_nonzero (c : Cycles g) : NeZero (duration g c) := span_nonzero _ _

def coords : (Σ c, ZMod (duration g c)) ≃ Point s :=
  (Equiv.sigmaAssoc (fun i c => ZMod (spanCycle (g i) c))).trans
    (Equiv.sigmaCongrRight fun i => cycleEquiv (g i))

@[simp] theorem coords_class (c : Cycles g) (z : ZMod (duration g c)) :
    (coords g ⟨c, z⟩).1 = belongs g c := rfl

theorem coords_rotate (c : Cycles g) (z : ZMod (duration g c)) :
    coords g ⟨c, z + 1⟩ = rename s g (coords g ⟨c, z⟩) :=
  congrArg (Sigma.mk c.1) (locate_succ (g c.1) c.2 z)

end
end P29.Orbits
