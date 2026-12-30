import Chart

/-! Formula (8) for row realizations. Its right hand side contains only
partitions and coefficients. No permutation representative is required. -/

namespace P29.Orbits
open Equiv MulAction
noncomputable section

variable {m : ℕ} (p : Nat.Partition m)

abbrev Sizes := ↥p.parts.toFinset
abbrev Numbered := (a : Sizes p) × Fin (p.parts.count a.val)

variable {p} {σ : Perm (Fin m)} (h : shape σ = p)

def lengthKey (h : shape σ = p) (c : Pieces σ) : Sizes p :=
  ⟨spanCycle σ c, Multiset.mem_toFinset.mpr <| by
    rw [← h, ← pieces_parts]
    exact Multiset.mem_map.mpr ⟨c, by simp, rfl⟩⟩

theorem key_count (a : Sizes p) :
    Fintype.card {c : Pieces σ // lengthKey h c = a} = p.parts.count a.val :=
  let e : {c : Pieces σ // lengthKey h c = a} ≃ {c // spanCycle σ c = a.val} :=
    Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
  (Fintype.card_congr e).trans <|
    (Fintype.card_subtype _).trans <|
      (pieces_count σ a.val).trans (congrArg (fun q => q.parts.count a.val) h)

def toPiece (h : shape σ = p) : Numbered p ≃ Pieces σ :=
  (Equiv.sigmaCongrRight fun a => (Fintype.equivFinOfCardEq (key_count h a)).symm).trans
    (Equiv.sigmaFiberEquiv (lengthKey h))

theorem toPiece_length (c : Numbered p) :
    c.1.val = spanCycle σ (toPiece h c) :=
  congrArg Subtype.val ((Fintype.equivFinOfCardEq (key_count h c.1)).symm c.2).property.symm

variable {J : Type*} {s : J → ℕ} (p₀ : Shapes s)

abbrev CycleLabels := (i : J) × Numbered (p₀ i)
abbrev labelClass (c : CycleLabels p₀) := c.1
def labelLength (c : CycleLabels p₀) := c.2.1.val

instance label_nonzero (c : CycleLabels p₀) : NeZero (labelLength p₀ c) :=
  ⟨((p₀ c.1).parts_pos (Multiset.mem_toFinset.mp c.2.1.property)).ne'⟩

variable {p₀} {g : Gamma s} (e : profile s g = p₀)

def identify (e : profile s g = p₀) : CycleLabels p₀ ≃ Cycles g :=
  Equiv.sigmaCongrRight fun i => toPiece (σ := g i) (congrFun e i)

theorem identify_length (c : CycleLabels p₀) :
    labelLength p₀ c = duration g (identify e c) :=
  toPiece_length (σ := g c.1) (congrFun e c.1) c.2

def cyclicIndex (e : profile s g = p₀) :
    (Σ c : CycleLabels p₀, ZMod (labelLength p₀ c)) ≃ Point s :=
  (Equiv.sigmaCongr (identify e) fun c =>
    (ZMod.ringEquivCongr (identify_length e c)).toEquiv).trans (coords g)

theorem cyclicIndex_step (c : CycleLabels p₀) (z : ZMod (labelLength p₀ c)) :
    cyclicIndex e ⟨c,z+1⟩ = rename s g (cyclicIndex e ⟨c,z⟩) :=
  let f := ZMod.ringEquivCongr (identify_length e c)
  have hs : f (z+1) = f z + 1 := by rw [map_add, map_one]
  (congrArg (fun w => coords g ⟨identify e c, w⟩) hs).trans <|
    coords_rotate g (identify e c) (f z)

variable [LinearOrder J]

def partitionChart (e : profile s g = p₀) : Chart g (labelLength p₀) (labelClass p₀) :=
  ⟨cyclicIndex e, fun _ _ => rfl, cyclicIndex_step e⟩

variable [Fintype J] (needs : J → ℕ)

def coefficient (p : Shapes s) : ℕ :=
  K (labelLength p) (fun q : Cross (labelClass p) => q.val.1) (fun q => q.val.2)
    (target (labelClass p) needs)

theorem fixed_eq_coeff (e : profile s g = p₀) :
    fixed s (Row s needs) g = coefficient needs p₀ :=
  (partitionChart e).fixed_count needs

/-- The weight in its full-partition form, including fixed points. -/
def multiplicity (p : Nat.Partition m) : ℕ :=
  m.factorial / (∏ a ∈ p.parts.toFinset, a ^ p.parts.count a * (p.parts.count a).factorial)

def partitionSum (s needs : J → ℕ) : ℕ :=
  (∑ p : Shapes s, (∏ i, multiplicity (p i)) * coefficient needs p) /
    (∏ i, (s i).factorial)

/-- The orbit count for actual rows, expressed using only partitions. -/
theorem row_formula (s needs : J → ℕ) :
    Nat.card (Quotient (orbitRel (Gamma s) (Row s needs))) = partitionSum s needs :=
  (row_orbits s needs).trans <| congrArg (· / ∏ i, (s i).factorial) <|
    Finset.sum_congr rfl fun p _ =>
      congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => weight_formula (p i))
        (fixed_eq_coeff needs (profile_rep s p))

/-- Summing over disjoint row tags, with class sets allowed to depend on the tag. -/
theorem table_formula {R : Type*} [Fintype R] {I : R → Type*}
    [∀ r, LinearOrder (I r)] [∀ r, Fintype (I r)] (sz need : ∀ r, I r → ℕ) :
    Nat.card (Σ r, Quotient (orbitRel (Gamma (sz r)) (Row (sz r) (need r)))) =
      ∑ r, partitionSum (sz r) (need r) :=
  Nat.card_sigma.trans <| Finset.sum_congr rfl fun r _ => row_formula (sz r) (need r)

end
end P29.Orbits
