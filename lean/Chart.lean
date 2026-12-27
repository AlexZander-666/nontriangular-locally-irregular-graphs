import Cycles
import Families

namespace P29.Orbits
open Equiv MulAction
noncomputable section

variable {J C : Type*} [LinearOrder J] {s : J → ℕ}
  {g : Gamma s} {n : C → ℕ} {cls : C → J}

/-- A common coordinate system for all occurrences of a cycle. -/
structure Chart (g : Gamma s) (n : C → ℕ) (cls : C → J) where
  e : (Σ c, ZMod (n c)) ≃ Point s
  hcls : ∀ c z, (e ⟨c,z⟩).1 = cls c
  step : ∀ c z, e ⟨c,z+1⟩ = rename s g (e ⟨c,z⟩)

def genuineChart (g : Gamma s) : Chart g (duration g) (belongs g) :=
  ⟨coords g, coords_class g, coords_rotate g⟩

namespace Chart
variable (D : Chart g n cls)

abbrev Patch (n : C → ℕ) (p : Cross cls) := Edge (n p.val.1) (n p.val.2)
abbrev Panel (n : C → ℕ) (cls : C → J) := Σ p : Cross cls, Patch n p

def pairEquiv : Panel n cls ≃ Candidate s :=
  let u : Panel n cls ≃
      {q : (Σ c, ZMod (n c)) × (Σ c, ZMod (n c)) // cls q.1.1 < cls q.2.1} :=
    { toFun := fun ⟨p, z⟩ => ⟨(⟨p.val.1, z.1⟩, ⟨p.val.2, z.2⟩), p.property⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ => ⟨⟨(a.1, b.1), h⟩, (a.2, b.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  u.trans <| Equiv.subtypeEquiv (D.e.prodCongr D.e) fun ⟨x, y⟩ => by
    change cls x.1 < cls y.1 ↔ (D.e x).1 < (D.e y).1
    rw [D.hcls x.1 x.2, D.hcls y.1 y.2]

theorem pair_step (p : Cross cls) (z : Patch n p) :
    D.pairEquiv ⟨p, z + (1,1)⟩ = moveEdge s g (D.pairEquiv ⟨p,z⟩) :=
  Subtype.ext (Prod.ext (D.step p.val.1 z.1) (D.step p.val.2 z.2))

variable [Fintype J] [Fintype C] [DecidableEq C] [∀ c, NeZero (n c)]

abbrev Raw (n : C → ℕ) (cls : C → J) := (p : Cross cls) → Set (Patch n p)
abbrev StablePanels (n : C → ℕ) (cls : C → J) :=
  Families n (fun p : Cross cls => p.val.1) (fun p => p.val.2)

def panels : Finset (Candidate s) ≃ Raw n cls :=
  let curried : Set (Panel n cls) ≃ Raw n cls :=
    { toFun := fun T p z => ⟨p,z⟩ ∈ T
      invFun := fun T e => e.2 ∈ T e.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let pre : Set (Candidate s) ≃ Set (Panel n cls) :=
    { toFun := fun T => D.pairEquiv ⁻¹' T
      invFun := fun T => D.pairEquiv.symm ⁻¹' T
      left_inv := fun T => Set.ext fun x => by simp
      right_inv := fun T => Set.ext fun x => by simp }
  Fintype.finsetEquivSet.trans (pre.trans curried)

variable (needs : J → ℕ)

omit [Fintype C] [DecidableEq C] [∀ c, NeZero (n c)] in
theorem stable_iff (T : Row s needs) :
    g • T = T ↔ ∀ p, Stable (D.panels T.val p) :=
  ⟨fun h p z => by
    change D.pairEquiv ⟨p,z⟩ ∈ T.val ↔ D.pairEquiv ⟨p,z + (1,1)⟩ ∈ T.val
    rw [D.pair_step, ← mem_smul s needs g T (D.pairEquiv ⟨p,z⟩), h],
   fun h => Subtype.ext <| Finset.ext fun e =>
     let ⟨w, hw⟩ := (moveEdge s g).surjective e
     let ⟨⟨p,z⟩, he⟩ := D.pairEquiv.surjective w
     have hs : D.pairEquiv ⟨p,z⟩ ∈ T.val ↔ D.pairEquiv ⟨p,z+(1,1)⟩ ∈ T.val := h p z
     by rw [← hw, mem_smul, ← he, ← D.pair_step]; exact hs⟩

omit [LinearOrder J] [Fintype J] [Fintype C] [∀ c, NeZero (n c)] in
theorem coord_card {E : Type*} (U : Set E) (i c : C) (f : E → ZMod (n i))
    (v : ZMod (n c)) :
    Nat.card {z : E // z ∈ U ∧ D.e ⟨i,f z⟩ = D.e ⟨c,v⟩} =
      if h : i = c then
        Nat.card {z : E // z ∈ U ∧ f z = cast (congrArg (fun t => ZMod (n t)) h.symm) v}
      else 0 := by
  by_cases h : i = c
  · subst c
    simp [D.e.injective.eq_iff]
  · simp [D.e.injective.eq_iff, h]

omit [LinearOrder J] in
def subSigma {I : Type*} {B : I → Type*} (Q : (Σ i, B i) → Prop) :
    {w // Q w} ≃ Σ i, {z : B i // Q ⟨i,z⟩} where
  toFun w := ⟨w.val.1, w.val.2, w.property⟩
  invFun w := ⟨⟨w.1, w.2.val⟩, w.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq C] in
theorem panel_count (T : Finset (Candidate s)) (f : Candidate s → Point s) (v : Point s) :
    (T.filter fun e => f e = v).card = ∑ p : Cross cls,
      Nat.card {z : Patch n p // z ∈ D.panels T p ∧ f (D.pairEquiv ⟨p,z⟩) = v} :=
  let Q : Candidate s → Prop := fun e => e ∈ T ∧ f e = v
  let R : Panel n cls → Prop := Q ∘ D.pairEquiv
  let e : Subtype R ≃ Subtype Q := Equiv.subtypeEquiv D.pairEquiv fun _ => Iff.rfl
  calc
    _ = Nat.card (Subtype Q) := by
      classical
      let _ := Fintype.ofFinite (Subtype Q)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card <| Finset.ext fun _ => by simp
    _ = _ := (Nat.card_congr (e.symm.trans (subSigma R))).trans Nat.card_sigma

theorem panel_degree (T : Finset (Candidate s)) (B : StablePanels n cls)
    (h : D.panels T = fun p => (B p).val) (c : C) (v : ZMod (n c)) :
    degreeAt s T (D.e ⟨c,v⟩) =
      pointDegree n (fun p : Cross cls => p.val.1) (fun p => p.val.2) B c v := by
  rw [degreeAt, D.panel_count, D.panel_count, ← Finset.sum_add_distrib, h]
  exact Finset.sum_congr rfl fun p _ => congrArg₂ (· + ·)
    (D.coord_card (B p).val p.val.1 c Prod.fst v)
    (D.coord_card (B p).val p.val.2 c Prod.snd v)

theorem panels_meet (T : Finset (Candidate s)) (B : StablePanels n cls)
    (h : D.panels T = fun p => (B p).val) :
    (∀ w, degreeAt s T w = needs w.1) ↔
      Meets n (fun p : Cross cls => p.val.1) (fun p => p.val.2) (target cls needs) B :=
  ⟨fun cnd c v => (D.panel_degree T B h c v).symm.trans <|
      (cnd _).trans (congrArg needs (D.hcls c v)),
    fun cond w =>
      let ⟨⟨c,v⟩, hw⟩ := D.e.surjective w
      by rw [← hw, D.panel_degree T B h, D.hcls]; exact cond c v⟩

def rowToPanels (T : fixedBy (Row s needs) g) : Realizations n cls needs :=
  let B : StablePanels n cls := fun p =>
    ⟨D.panels T.val.val p, (D.stable_iff needs T.val).mp T.property p⟩
  ⟨B, (D.panels_meet needs T.val.val B rfl).mp T.val.property⟩

def panelsToRow (B : Realizations n cls needs) : fixedBy (Row s needs) g :=
  let U := fun p => (B.val p).val
  let T := D.panels.symm U
  have h : D.panels T = U := D.panels.apply_symm_apply U
  let R : Row s needs := ⟨T, (D.panels_meet needs T B.val h).mpr B.property⟩
  have he : ∀ p, Stable (D.panels T p) := fun p => by rw [h]; exact (B.val p).property
  ⟨R, (D.stable_iff needs R).mpr he⟩

def fixedRowEquiv : fixedBy (Row s needs) g ≃ Realizations n cls needs where
  toFun := D.rowToPanels needs
  invFun := D.panelsToRow needs
  left_inv T := Subtype.ext (Subtype.ext (D.panels.symm_apply_apply T.val.val))
  right_inv B := Subtype.ext <| funext fun p => Subtype.ext <|
    congrFun (D.panels.apply_symm_apply (fun q => (B.val q).val)) p

include D in
theorem fixed_count :
    fixed s (Row s needs) g =
      K n (fun p : Cross cls => p.val.1) (fun p => p.val.2) (target cls needs) :=
  (Nat.card_congr (D.fixedRowEquiv needs)).trans (fixed_family_coeff n cls needs)

end Chart

variable [Fintype J] (s needs : J → ℕ)

theorem real_fixed (g : Gamma s) :
    fixed s (Row s needs) g =
      K (duration g) (fun p : Cross (belongs g) => p.val.1) (fun p => p.val.2)
        (target (belongs g) needs) :=
  (genuineChart g).fixed_count needs

end
end P29.Orbits
