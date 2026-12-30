import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace P29
variable {V : Type} [Fintype V]
local instance (priority := 2000) decAdj (G : SimpleGraph V) : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _

def Local (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → G.degree x ≠ G.degree y

def Cluster (H : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → H.degree x = H.degree y → H.Adj x y

def MaximalLocal (G : SimpleGraph V) : Prop :=
  Local G ∧ ∀ F : SimpleGraph V, Local F → F.edgeFinset.card ≤ G.edgeFinset.card

def MinDeletion (H : SimpleGraph V) : Prop :=
  Cluster H ∧ ∀ K : SimpleGraph V, Cluster K → H.edgeFinset.card ≤ K.edgeFinset.card

theorem complement_eq (G : SimpleGraph V) (x y : V) :
    Gᶜ.degree x = Gᶜ.degree y ↔ G.degree x = G.degree y := by
  exact (fun (_ : G.degree x < Fintype.card V) (_ : G.degree y < Fintype.card V) => by grind [degree_compl]) (G.degree_lt_card_verts x) (G.degree_lt_card_verts y)

theorem local_iff (G : SimpleGraph V) : Local G ↔ Cluster Gᶜ :=
  ⟨fun h x y hxy eq => (compl_adj G x y).mpr
    ⟨hxy, fun e => h x y e ((complement_eq G x y).mp eq)⟩,
   fun h x y e eq => ((compl_adj G x y).mp
    (h x y e.ne ((complement_eq G x y).mpr eq))).2 e⟩

theorem edge_balance (G : SimpleGraph V) :
    2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card =
      Fintype.card V * (Fintype.card V - 1) :=
  calc
    _ = ∑ x, (G.degree x + Gᶜ.degree x) := by
      rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges, Gᶜ.sum_degrees_eq_twice_card_edges]
    _ = ∑ _ : V, (Fintype.card V - 1) := sum_congr rfl fun x _ =>
      (G.degree_compl x).symm ▸ Nat.add_sub_of_le (Nat.le_sub_one_of_lt (G.degree_lt_card_verts x))
    _ = _ := by simp

theorem edge_dual (G F : SimpleGraph V) :
    F.edgeFinset.card ≤ G.edgeFinset.card ↔ Gᶜ.edgeFinset.card ≤ Fᶜ.edgeFinset.card :=
  (fun (_ : 2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card =
       2 * F.edgeFinset.card + 2 * Fᶜ.edgeFinset.card) => by omega)
    ((edge_balance G).trans (edge_balance F).symm)

theorem optimize_iff (G : SimpleGraph V) : MaximalLocal G ↔ MinDeletion Gᶜ :=
  ⟨fun h => ⟨(local_iff G).mp h.1, fun K hk =>
    (compl_compl K) ▸ (edge_dual G Kᶜ).mp (h.2 Kᶜ ((local_iff Kᶜ).mpr
      ((compl_compl K).symm ▸ hk)))⟩,
   fun h => ⟨(local_iff G).mpr h.1, fun F hf =>
    (edge_dual G F).mpr (h.2 Fᶜ ((local_iff F).mp hf))⟩⟩

def fibre (H : SimpleGraph V) (i : ℕ) := univ.filter fun x => H.degree x + 1 = i

def outside (H : SimpleGraph V) (x : V) :=
  (H.neighborFinset x).filter fun y => H.degree y ≠ H.degree x

theorem internal (H : SimpleGraph V) (h : Cluster H) (x : V) :
    ((H.neighborFinset x).filter fun y => H.degree y = H.degree x) =
    (fibre H (H.degree x + 1)).erase x := by
  ext y
  simp [fibre]
  exact fun eq => ⟨fun e => e.ne.symm, fun ne => h x y (Ne.symm ne) eq.symm⟩

theorem demand (H : SimpleGraph V) (h : Cluster H) (x : V) :
    (fibre H (H.degree x + 1)).card + (outside H x).card = H.degree x + 1 := by
  have hf : x ∈ fibre H (H.degree x + 1) := by simp [fibre]
  have part := card_filter_add_card_filter_not (s := H.neighborFinset x)
    (fun y => H.degree y = H.degree x)
  rw [internal H h x, card_neighborFinset_eq_degree] at part
  have shrink := card_erase_add_one hf
  exact (show (fibre H (H.degree x + 1)).card +
    ((H.neighborFinset x).filter fun y => ¬ H.degree y = H.degree x).card =
      H.degree x + 1 from by omega)

theorem capacity (H : SimpleGraph V) (h : Cluster H) (i : ℕ) :
    (fibre H i).card ≤ i :=
  (fibre H i).eq_empty_or_nonempty.elim (fun he => by simp [he])
    fun ⟨x,hx⟩ =>
      ((mem_filter.mp hx).2 : H.degree x + 1 = i) ▸
        Nat.le.intro (demand H h x)

def Realizes (H : SimpleGraph V) (c : V → ℕ) : Prop :=
  (∀ x y, x ≠ y → c x = c y → H.Adj x y) ∧
  (∀ x, (univ.filter fun y => c y = c x).card +
    ((H.neighborFinset x).filter fun y => c y ≠ c x).card = c x)

theorem realizes_canonical (H : SimpleGraph V) (h : Cluster H) :
    Realizes H (fun x => H.degree x + 1) :=
  ⟨fun x y ne eq => h x y ne (Nat.add_right_cancel eq),
   fun x => by simpa [fibre, outside] using demand H h x⟩

theorem realizes_iff (H : SimpleGraph V) (c : V → ℕ) :
    Realizes H c ↔ Cluster H ∧ c = fun x => H.degree x + 1 := by
  have recover (r : Realizes H c) (x : V) : c x = H.degree x + 1 := by
    have inside : ((H.neighborFinset x).filter fun y => c y = c x) =
        (univ.filter fun y => c y = c x).erase x :=
      Finset.ext fun y => by
        simp only [mem_filter, mem_neighborFinset, mem_erase, mem_univ, true_and]
        exact ⟨fun a => ⟨a.1.ne.symm, a.2⟩, fun a => ⟨r.1 x y a.1.symm a.2.symm, a.2⟩⟩
    have part := card_filter_add_card_filter_not (s := H.neighborFinset x)
      (fun y => c y = c x)
    rw [inside, card_neighborFinset_eq_degree] at part
    have shrink := card_erase_add_one (show x ∈ univ.filter (fun y => c y = c x) by simp)
    have hp := r.2 x
    simp only [ne_eq] at hp
    omega
  exact ⟨fun r => ⟨fun x y ne eq => r.1 x y ne
    ((recover r x).trans ((congrArg Nat.succ eq).trans (recover r y).symm)), funext (recover r)⟩,
    fun ⟨h,hc⟩ => hc.symm ▸ realizes_canonical H h⟩
end P29
