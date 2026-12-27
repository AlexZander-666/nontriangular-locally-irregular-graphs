import Ranking

/-! Labelled count for the same rows and vertex sets as the construction.
A class assignment records the degree class of every label. It forgets only
the order of the vertices inside each class, not the incident edges. -/

namespace P29.Profiles
open SimpleGraph P29.Orbits P29.Standard
open scoped Classical
noncomputable section

variable {n h t : ℕ}
local instance (priority := 2000) decLabelled {V : Type} [Fintype V] (G : SimpleGraph V) :
    DecidableRel G.Adj := decAdj G

/-- Assign the actual labels to the degree classes with prescribed sizes. -/
abbrev Assignment (s : Fin n → ℕ) :=
  {f : Fin n → Fin n // ∀ i, Fintype.card {x // f x = i} = s i}

variable {s : Fin n → ℕ}

def assignmentOrder (b : Assignment s) : Point s ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i => (Fintype.equivFinOfCardEq (b.property i)).symm).trans
    (Equiv.sigmaFiberEquiv b.val)

theorem assigned (b : Assignment s) (x : Point s) : b.val (assignmentOrder b x) = x.1 :=
  ((Fintype.equivFinOfCardEq (b.property x.1)).symm x.2).property

theorem assigned_inv (b : Assignment s) (v : Fin n) :
    ((assignmentOrder b).symm v).1 = b.val v :=
  (assigned b ((assignmentOrder b).symm v)).symm.trans <|
    congrArg b.val ((assignmentOrder b).apply_symm_apply _)

def assignmentOf (e : Fin n ≃ Point s) : Assignment s :=
  ⟨fun x => (e x).1, fun i =>
    let f : {x // (e x).1 = i} ≃ {z : Point s // z.1 = i} := e.subtypeEquiv fun _ => Iff.rfl
    (Fintype.card_congr (f.trans (Standard.classEquiv s i).symm)).trans (Fintype.card_fin _)⟩

def orderedAssignment (u : Assignment s × Gamma s) : Fin n ≃ Point s :=
  (assignmentOrder u.1).symm.trans (rename s u.2)

theorem recover_assignment (u : Assignment s × Gamma s) :
    assignmentOf (orderedAssignment u) = u.1 :=
  Subtype.ext (funext (assigned_inv u.1))

theorem ordered_injective : Function.Injective (orderedAssignment (s := s)) := by
  rintro ⟨b,g⟩ ⟨c,k⟩ he
  have hb : b = c := (recover_assignment (b,g)).symm.trans <|
    (congrArg assignmentOf he).trans (recover_assignment (c,k))
  subst c
  refine Prod.ext rfl (funext fun i => Equiv.ext fun j => ?_)
  have h₀ := DFunLike.congr_fun he (assignmentOrder b ⟨i,j⟩)
  change rename s g ((assignmentOrder b).symm _) = rename s k ((assignmentOrder b).symm _) at h₀
  rw [Equiv.symm_apply_apply] at h₀
  exact eq_of_heq (Sigma.mk.inj h₀).2

theorem ordered_surjective : Function.Surjective (orderedAssignment (s := s)) :=
  fun e =>
    let b := assignmentOf e
    let f := (assignmentOrder b).trans e
    have hf : ∀ x, (f x).1 = x.1 := assigned b
    let ⟨g,hg⟩ := acts_by_classes s f hf
    ⟨(b,g), Equiv.ext fun x =>
      (hg ((assignmentOrder b).symm x)).trans <|
        congrArg e ((assignmentOrder b).apply_symm_apply x)⟩

def assignmentEquiv (s : Fin n → ℕ) : Assignment s × Gamma s ≃ (Fin n ≃ Point s) :=
  Equiv.ofBijective orderedAssignment ⟨ordered_injective, ordered_surjective⟩

theorem assignment_card (r : Profile n h t) :
    Nat.card (Assignment r.val) = n.factorial / ∏ i, (r.val i).factorial :=
  Nat.eq_div_of_mul_eq_left (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne' <| calc
    _ = Nat.card (Assignment r.val × Gamma r.val) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Gamma r.val), group_card]
    _ = Nat.card (Fin n ≃ Point r.val) := Nat.card_congr (assignmentEquiv r.val)
    _ = n.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_equiv (reorder r),
      Fintype.card_fin]

/-- Pull a row back to the chosen labels. The orientation here is that of
the deletion graph, so its degrees determine the assignment directly. -/
def lifted (b : Assignment s) (T : Real s) : SimpleGraph (Fin n) :=
  (graph T).comap (assignmentOrder b).symm

theorem lifted_class (r : Profile n h t) (b : Assignment r.val) (T : Real r.val) :
    color (lifted b T) = b.val :=
  let f := (assignmentOrder b).symm
  let e : lifted b T ≃g graph T := Iso.comap f (graph T)
  funext fun x => inj <| calc
    label (color (lifted b T) x) = (lifted b T).degree x + 1 := rfl
    _ = (graph T).degree (f x) + 1 := congrArg Nat.succ (e.degree_eq x).symm
    _ = label (f x).1 := (of_row _ label inj r.property.capacity T).2 _
    _ = label (b.val x) := congrArg label (assigned_inv b x)

theorem lifted_profile (r : Profile n h t) (b : Assignment r.val) (T : Real r.val) :
    prof (lifted b T) = r.val :=
  profile_transport (Iso.comap (assignmentOrder b).symm (graph T))
    (of_row _ label inj r.property.capacity T).2

theorem lifted_minimal (p : Params n h t) (r : Profile n h t)
    (b : Assignment r.val) (T : Real r.val) : MinDeletion (lifted b T) :=
  (characterization p _).mpr
    ⟨cluster_pull (Iso.comap (assignmentOrder b).symm (graph T))
      (of_row _ label inj r.property.capacity T).1,
      (lifted_profile r b T).symm ▸ r.property⟩

theorem comap_cancel {V W : Type} (e : V ≃ W) (H : SimpleGraph W) :
    (H.comap e).comap e.symm = H := by
  rw [SimpleGraph.comap_comap, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply,
    SimpleGraph.comap_id]

theorem lifted_inj (b : Assignment s) : Function.Injective (lifted b) :=
  fun T U he => graph_injective <|
    (comap_cancel (assignmentOrder b).symm (graph T)).symm.trans <|
      (congrArg (fun H : SimpleGraph (Fin n) => H.comap (assignmentOrder b)) he).trans <|
        comap_cancel (assignmentOrder b).symm (graph U)

abbrev LabelledRows (n h t : ℕ) :=
  Σ r : Profile n h t, Assignment r.val × Real r.val

def assemble (p : Params n h t) (z : LabelledRows n h t) : Opt n :=
  ⟨(lifted z.2.1 z.2.2)ᶜ, (optimize_iff _).mpr <| by
    rw [compl_compl]; exact lifted_minimal p z.1 z.2.1 z.2.2⟩

theorem assemble_inj (p : Params n h t) : Function.Injective (assemble p) := by
  rintro ⟨r,b,T⟩ ⟨q,c,U⟩ he
  have hd : lifted b T = lifted c U := compl_injective (congrArg Subtype.val he)
  have hr : r = q := Subtype.ext <| (lifted_profile r b T).symm.trans <|
    (congrArg prof hd).trans (lifted_profile q c U)
  subst q
  have hb : b = c := Subtype.ext <| (lifted_class r b T).symm.trans <|
    (congrArg color hd).trans (lifted_class r c U)
  subst c
  exact congrArg (fun X : Real r.val => (⟨r,b,X⟩ : LabelledRows n h t)) (lifted_inj b hd)

theorem assemble_surj (p : Params n h t) : Function.Surjective (assemble p) := by
  intro G
  let H := G.valᶜ
  have hm : MinDeletion H := (optimize_iff _).mp G.property
  let r : Profile n h t := ⟨prof H, good p hm⟩
  let b : Assignment r.val := ⟨color H, fun i => by rw [Fintype.card_subtype]; rfl⟩
  let K := H.comap (assignmentOrder b)
  let e : K ≃g H := Iso.comap (assignmentOrder b) H
  have hc (x : Point r.val) : K.degree x + 1 = label x.1 :=
    (congrArg Nat.succ (e.degree_eq x).symm).trans (congrArg label (assigned b x))
  obtain ⟨T,he⟩ := to_row r.val label inj K (cluster_pull e hm.1) hc
  have hh : lifted b T = H :=
    (congrArg (fun F : SimpleGraph (Point r.val) => F.comap (assignmentOrder b).symm) he).trans
      (comap_cancel (assignmentOrder b) H)
  exact ⟨⟨r,b,T⟩, Subtype.ext <| (congrArg Compl.compl hh).trans (compl_compl G.val)⟩

/-- Exact equality of labelled graphs, before any orbit quotient. -/
def labelledEquiv (p : Params n h t) : LabelledRows n h t ≃ Opt n :=
  Equiv.ofBijective (assemble p) ⟨assemble_inj p, assemble_surj p⟩

theorem labelled_count (p : Params n h t) :
    Nat.card (Opt n) = ∑ s : Profile n h t,
      (n.factorial / ∏ i, (s.val i).factorial) * L s.val :=
  (Nat.card_congr (labelledEquiv p).symm).trans <| Nat.card_sigma.trans <|
    Finset.sum_congr rfl fun r _ => (Nat.card_prod _ _).trans <|
      congrArg₂ (· * ·) (assignment_card r)
        ((Nat.card_congr (numbering r.val)).trans (Nat.card_fin _))

end
end P29.Profiles
