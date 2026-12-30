import Profiles
import Standard

open SimpleGraph P29.Orbits P29.Standard MulAction
open scoped Classical
noncomputable section
namespace P29.Profiles
variable {n h t : ℕ}
local instance (priority := 2000) decQ {V : Type} [Fintype V] (G : SimpleGraph V) : DecidableRel G.Adj := decAdj G

def deleted (s : Profile n h t) (T : Real s.1) :=
  (graph T).comap (reorder s)

def restore (s : Profile n h t) (T : Real s.1) : deleted s T ≃g graph T :=
  Iso.comap _ _

theorem profile_deleted (s : Profile n h t) (T : Real s.1) :
    prof (deleted s T) = s.1 :=
  profile_transport (restore s T) (of_row s.1 label inj s.2.capacity T).2

theorem minimal_deleted (p : Params n h t) (s : Profile n h t) (T : Real s.1) :
    MinDeletion (deleted s T) :=
  (characterization p _).mpr
    ⟨cluster_pull (restore s T) (of_row _ label inj s.2.capacity T).1,
     (profile_deleted s T).symm ▸ s.2⟩

def original (p : Params n h t) (s : Profile n h t) (T : Real s.1) : Opt n :=
  ⟨(deleted s T)ᶜ,(optimize_iff _).mpr (by rw [compl_compl];exact minimal_deleted p s T)⟩

theorem equiv_rows (p : Params n h t) (s : Profile n h t) (T U : Real s.1) :
    (rel n).r (original p s T) (original p s U) ↔
      (orbitRel (Gamma s.1) (Real s.1)) T U := by
  rw [orbitRel_apply, mem_orbit_iff]
  refine Iff.trans ?_ (iso_iff s.1 label inj s.2.capacity U T)
  change Nonempty ((deleted s T)ᶜ ≃g (deleted s U)ᶜ) ↔ _
  constructor
  · rintro ⟨e⟩
    have eq := opp e.symm
    rw [compl_compl,compl_compl] at eq
    exact ⟨(restore s U).symm.trans (eq.trans (restore s T))⟩
  · rintro ⟨e⟩
    exact ⟨opp ((restore s T).trans (e.symm.trans (restore s U).symm))⟩

def decode (p : Params n h t) (z : Tagged n h t) : Types n :=
  Quotient.lift (fun T => Quotient.mk (rel n) (original p z.1 T))
    (fun _ _ e => Quotient.sound ((equiv_rows p z.1 _ _).mpr e)) z.2

theorem decode_inj (p : Params n h t) : Function.Injective (decode p) := by
  rintro ⟨s,x⟩ ⟨r,y⟩
  induction x using Quotient.inductionOn with | _ T =>
  induction y using Quotient.inductionOn with | _ U =>
  intro he
  have eq : Nonempty ((deleted s T)ᶜ ≃g (deleted r U)ᶜ) := Quotient.exact he
  have e' := opp eq.some
  rw [compl_compl,compl_compl] at e'
  have same : s = r := Subtype.ext ((profile_deleted s T).symm.trans
    ((iso_prof e').trans (profile_deleted r U)))
  subst r
  exact congrArg (fun a => Sigma.mk s a : Orb s.1 → Tagged n h t)
    (Quotient.sound ((equiv_rows p s T U).mp eq))

theorem represent (p : Params n h t) (G : Opt n) :
    ∃ s : Profile n h t, ∃ T : Real s.1, (rel n).r (original p s T) G := by
  let H := G.valᶜ
  have hm : MinDeletion H := (optimize_iff _).mp G.property
  let s : Profile n h t := ⟨prof H,good p hm⟩
  let K := H.comap (standardize H)
  let e : K ≃g H := Iso.comap (standardize H) H
  have col (x : Point (prof H)) : K.degree x + 1 = label x.1 := by
    rw [← e.degree_eq x]
    exact congrArg label (standardize_color H x)
  obtain ⟨T,he⟩ := to_row (prof H) label inj K (cluster_pull e hm.1) col
  refine ⟨s,T,?_⟩
  have eq : graph T ≃g H := he.symm ▸ e
  have orig := opp ((restore s T).trans eq)
  unfold H at orig
  rw [compl_compl] at orig
  exact ⟨orig⟩

theorem decode_surj (p : Params n h t) : Function.Surjective (decode p) := by
  intro q
  induction q using Quotient.inductionOn with | _ G =>
  obtain ⟨s,T,he⟩ := represent p G
  exact ⟨⟨s,Quotient.mk _ T⟩,Quotient.sound he⟩

def quotient_equiv (p : Params n h t) : Tagged n h t ≃ Types n :=
  Equiv.ofBijective (decode p) ⟨decode_inj p,decode_surj p⟩

instance profilesFinite (n h t : ℕ) : Fintype (Profile n h t) := Fintype.ofFinite _

theorem orbit_count (p : Params n h t) :
    N n = ∑ s : Profile n h t, Nat.card (Orb s.val) :=
  (Nat.card_congr (quotient_equiv p).symm).trans Nat.card_sigma

theorem weighted_count (p : Params n h t) :
    N n = ∑ s : Profile n h t,
      (∑ z : Shapes s.val, (∏ i, weight (z i)) *
        fixed s.val (Real s.val) (rep s.val z)) /
       (∏ i, (s.val i).factorial) :=
  (orbit_count p).trans <| Finset.sum_congr rfl fun s _ => row_orbits s.val (need s.val)

end P29.Profiles
