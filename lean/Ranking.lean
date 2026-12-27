import Quotients
import DP
open P29.Orbits Finset MvPolynomial
open scoped Classical
namespace P29.Profiles
noncomputable section
variable {n h t : ℕ} (s : Fin n → ℕ)

def available : Finset (Candidate s) :=
  univ.filter fun e => 0 < need s e.val.1.1 ∧ 0 < need s e.val.2.1

def request : Point s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => need s x.1

def w (e : Candidate s) : Point s → ℤ :=
  DP.signed (DP.pairWeight e.val.1 e.val.2 1 1)

def L := DP.count (w s) (available s).toList (DP.signed (request s))

theorem coeff_L : L s = coeff (request s)
    (∏ e ∈ available s, (1 + X e.val.1 * X e.val.2 : MvPolynomial (Point s) ℕ)) := by
  have he := DP.edge_coeff (fun e : Candidate s => e.val.1)
    (fun e => e.val.2) (request s) (available s).nodup_toList
  rw [toList_toFinset] at he
  exact he

theorem support_edges (T : Real s) : T.1 ⊆ available s := by
  intro e he
  have h1 := T.2 e.val.1
  have h2 := T.2 e.val.2
  have a := card_pos.mpr (show (T.1.filter fun f => f.val.1 = e.val.1).Nonempty from
    ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
  have b := card_pos.mpr (show (T.1.filter fun f => f.val.2 = e.val.2).Nonempty from
    ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
  unfold degreeAt at h1 h2
  exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩

theorem score_edge (S : Finset (Candidate s)) (x : Point s) :
    (∑ e ∈ S, w s e) x = (degreeAt s S x : ℤ) := by
  have hw : w s = DP.incidence (fun e : Candidate s => e.val.1) (fun e => e.val.2) :=
    (DP.incidence_eq _ _).symm
  rw [hw,sum_apply,degreeAt,card_filter,card_filter]
  simp [DP.incidence,sum_add_distrib]

theorem valid_choice (S : Finset (Candidate s)) :
    (∀ v, degreeAt s S v = need s v.1) ↔
      S ⊆ (available s).toList.toFinset ∧ (∑ e ∈ S, w s e) = DP.signed (request s) := by
  rw [toList_toFinset,funext_iff]
  simp only [score_edge,DP.signed,request,Int.ofNat_inj]
  exact ⟨fun h => ⟨support_edges s ⟨S,h⟩,h⟩,And.right⟩

def numbering : Real s ≃ Fin (L s) :=
  (Equiv.subtypeEquiv (Equiv.refl _) (valid_choice s)).trans
    (DP.coding _ _ (available s).nodup_toList _)

def build (p : Params n h t) (r : Profile n h t) (i : Fin (L r.val)) : Opt n :=
  original p r ((numbering r.val).symm i)

theorem rank_right (r : Profile n h t) (i : Fin (L r.val)) :
    numbering r.val ((numbering r.val).symm i) = i :=
  (numbering r.val).apply_symm_apply i

theorem rank_left (r : Profile n h t) (T : Real r.val) :
    (numbering r.val).symm (numbering r.val T) = T :=
  (numbering r.val).symm_apply_apply T

theorem exhaustive (p : Params n h t) (G : SimpleGraph (Fin n)) :
    MaximalLocal G ↔ ∃ r : Profile n h t, ∃ i : Fin (L r.val),
      Nonempty ((build p r i).val ≃g G) := by
  constructor
  · intro hG
    obtain ⟨r,T,e⟩ := represent p ⟨G,hG⟩
    refine ⟨r,numbering r.val T,?_⟩
    rw [build,rank_left]
    exact e
  · rintro ⟨r,i,⟨e⟩⟩
    let K := (build p r i).val
    have hm : MaximalLocal K := (build p r i).property
    refine ⟨?_,fun F hF => (hm.2 _ hF).trans_eq e.card_edgeFinset_eq⟩
    intro x y adj eq
    have ha : K.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr adj
    exact hm.1 _ _ ha ((e.symm.degree_eq x).trans (eq.trans (e.symm.degree_eq y).symm))
end
end P29.Profiles
