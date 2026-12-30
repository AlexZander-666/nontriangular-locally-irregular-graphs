import Pairing

/-! Four vertices suffice to refute independent arbitrary pairings of two
nonsingleton colours. This is a control on coloured tables, not an optimum. -/
namespace P29.Three.Control
open SimpleGraph
abbrev V := Bool × Bool

def matching : SimpleGraph V where
  Adj x y := x.1 ≠ y.1 ∧ x.2 = y.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tag (x : V) := x.1

theorem records (x y : V) (eq : tag x = tag y) :
    refineColor matching tag x = refineColor matching tag y :=
  let e := Equiv.swap x.2 y.2
  have key (b : Bool) : x.2 = b ↔ y.2 = e b :=
    e.injective.eq_iff.symm.trans (by rw [show e x.2 = y.2 from Equiv.swap_apply_left ..])
  Prod.ext eq (funext fun k =>
    count_congr (Equiv.prodCongr (Equiv.refl Bool) e)
      (fun z => matching.Adj x z ∧ tag z = k) (fun z => matching.Adj y z ∧ tag z = k)
      (fun z => and_congr (and_congr (not_congr (iff_of_eq
        (congrArg (fun a => a = z.1) eq))) (key z.2)) Iff.rfl))

theorem stable : Stable matching matching tag tag 0 :=
  fun x y => ⟨by cases x <;> cases y <;> exact records _ _,
    fun h => (forget_joint matching matching tag tag 0 x).symm.trans
      ((congrArg (forget 0) h).trans (forget_joint matching matching tag tag 0 y))⟩


def bad : V ≃ V := Equiv.swap (true,false) (true,true)

theorem bad_color (x : V) : tag (bad x) = tag x :=
  by simp only [bad,Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> rfl

theorem bad_edge :
    matching.Adj (false,false) (true,false) ∧
    ¬matching.Adj (bad (false,false)) (bad (true,false)) :=
  ⟨⟨Bool.false_ne_true,rfl⟩,fun h => Bool.false_ne_true h.2⟩

open scoped Classical in
theorem count_bool (P : V → Prop) (e : {x // P x} ≃ Bool) : count P = 2 :=
  (Fintype.card_congr e).trans Fintype.card_bool

theorem two_cells :
    Stable matching matching tag tag 0 ∧
    (∀ k, sizes tag k = 2) ∧
    Witness matching matching tag tag (fun _ _ => False) ∧
    (∀ x, tag (bad x) = tag x) ∧
    ¬(∀ x y, matching.Adj (bad x) (bad y) ↔ matching.Adj x y) :=
  have size (k : Bool) : sizes tag k = 2 :=
    let e : {x // tag x = k} ≃ Bool :=
      ⟨fun x => x.val.2,fun b => ⟨(k,b),rfl⟩,
       fun x => Subtype.ext (Prod.ext x.property.symm rfl),fun _ => rfl⟩
    count_bool _ e
  ⟨stable,size,⟨⟨Equiv.refl V,fun {_ _} => Iff.rfl⟩,fun _ => rfl,fun _ _ h => h.elim⟩,
    bad_color,fun h => bad_edge.2 ((h _ _).mpr bad_edge.1)⟩

end P29.Three.Control
