import Orbits

namespace P29.Orbits
open Equiv MulAction

variable {J : Type*} [LinearOrder J] (s needs : J → ℕ)

abbrev Point := (i : J) × Fin (s i)
abbrev Candidate := {e : Point s × Point s // e.1.1 < e.2.1}

def degreeAt (T : Finset (Candidate s)) (v : Point s) :=
  (T.filter fun e => e.val.1 = v).card + (T.filter fun e => e.val.2 = v).card

abbrev Row := {T : Finset (Candidate s) // ∀ v, degreeAt s T v = needs v.1}

def rename (g : Gamma s) : Perm (Point s) := Equiv.sigmaCongrRight fun i => g i

omit [LinearOrder J] in
@[simp] theorem rename_mk (g : Gamma s) (i : J) (v : Fin (s i)) :
    rename s g ⟨i, v⟩ = ⟨i, g i v⟩ := rfl

omit [LinearOrder J] in
@[simp] theorem rename_fst (g : Gamma s) (v : Point s) : (rename s g v).1 = v.1 := rfl

def moveEdge (g : Gamma s) : Perm (Candidate s) :=
  Equiv.subtypeEquiv ((rename s g).prodCongr (rename s g)) fun _ => Iff.rfl

@[simp] theorem moveEdge_fst (g : Gamma s) (e : Candidate s) :
    (moveEdge s g e).val.1 = rename s g e.val.1 := rfl

@[simp] theorem moveEdge_snd (g : Gamma s) (e : Candidate s) :
    (moveEdge s g e).val.2 = rename s g e.val.2 := rfl

theorem degree_move (g : Gamma s) (T : Finset (Candidate s)) (v : Point s) :
    degreeAt s (T.map (moveEdge s g).toEmbedding) (rename s g v) = degreeAt s T v := by
  simp [degreeAt, Finset.filter_map, Function.comp_def]

def shiftRow (g : Gamma s) (T : Row s needs) : Row s needs :=
  ⟨T.val.map (moveEdge s g).toEmbedding, fun w =>
    let ⟨v, hv⟩ := (rename s g).surjective w
    hv ▸ (degree_move s g T.val v).trans (T.property v)⟩

instance rowAction : MulAction (Gamma s) (Row s needs) where
  smul := shiftRow s needs
  one_smul T := Subtype.ext <| Finset.ext fun e => Finset.mem_map' (moveEdge s 1).toEmbedding
    (a := e) (s := T.val)
  mul_smul g h T := Subtype.ext (Finset.map_map (moveEdge s h).toEmbedding
    (moveEdge s g).toEmbedding T.val).symm

@[simp] theorem mem_smul (g : Gamma s) (T : Row s needs) (e : Candidate s) :
    moveEdge s g e ∈ (g • T).val ↔ e ∈ T.val :=
  Finset.mem_map' (moveEdge s g).toEmbedding

variable [Fintype J]

theorem row_orbits :
    Nat.card (Quotient (orbitRel (Gamma s) (Row s needs))) =
      (∑ p : Shapes s, (∏ i, weight (p i)) * fixed s (Row s needs) (rep s p)) /
        (∏ i, (s i).factorial) :=
  row_average s (Row s needs)

end P29.Orbits
