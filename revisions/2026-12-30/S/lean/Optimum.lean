import Ready
import ThreeCase
import Translate
import Upper

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace P29
local instance (priority := 2000) decO {V : Type} [Fintype V] (G : SimpleGraph V) :
    DecidableRel G.Adj := decAdj G

def NonTri (n : ℕ) : Prop := ∀ k : ℕ, n ≠ k * (k+1) / 2
def T (h : ℕ) := ∑ i ∈ range h, i
def target (h t : ℕ) : ℤ := Scalar.I h t (base h t)
structure Params (n h t : ℕ) : Prop where
  card : n = T h + t
  height : 3 ≤ h
  pos : 1 ≤ t
  lt : t < h

theorem params_exist {n : ℕ} (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, Params n h t := by
  have step (a : ℕ) : T (a+1) = T a + a := sum_range_succ _ _
  have ne (k : ℕ) : n ≠ T (k+1) := by
    rw [T,sum_range_id,Nat.add_sub_cancel,mul_comm]
    exact nt k
  have large : ∃ k, n < T (k+1) := ⟨n+1,by rw [step];omega⟩
  let h := Nat.find large
  have hu : n < T (h+1) := Nat.find_spec large
  have hh : 3 ≤ h := by
    by_contra! hl
    have hm : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hm with he|he|he <;> rw [he] at hu <;> norm_num [T,sum_range_succ] at hu <;> omega
  have lo : T h < n := by
    have hb := Nat.find_min large (m := h-1) (show h-1 < h by omega)
    have hc := ne (h-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at hb hc
    omega
  rw [step] at hu
  exact ⟨h,n-T h,by constructor <;> omega⟩

variable {n h t : ℕ}
theorem witness (p : Params n h t) :
    ∃ H : SimpleGraph (Fin n), Cluster H ∧ (H.edgeFinset.card : ℤ) = target h t := by
  have ht := p.pos
  have hd := p.lt
  rcases Translate.actual_attainment h (t := t) (by omega) (by omega) with
    ⟨v,hv⟩ | ⟨w,a,b,f,ab,af,bf,args⟩
  · obtain ⟨H,hc,he⟩ := Build.realize hv p.card
    exact ⟨H,hc,by unfold target;omega⟩
  · obtain ⟨H,hc,he⟩ := Balance.three_case p.card p.height args
    rw [Translate.base_eq,Scalar.slack] at he
    exact ⟨H,hc,by unfold target;omega⟩

theorem Params.card_int (p : Params n h t) :
    (Fintype.card (Fin n) : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t := by
  simp [p.card,T]

theorem min_iff (p : Params n h t) (H : SimpleGraph (Fin n)) :
    MinDeletion H ↔ Cluster H ∧ (H.edgeFinset.card : ℤ) = target h t := by
  have hh := p.height
  obtain ⟨m,rfl⟩ := (show ∃ m, h = m+2 from ⟨h-2,by omega⟩)
  have lb (K : SimpleGraph (Fin n)) (c : Cluster K) :
      target (m+2) t ≤ (K.edgeFinset.card : ℤ) :=
    lower_bound K m t c p.card_int
  obtain ⟨K,ck,ek⟩ := witness p
  exact ⟨fun z => ⟨z.1, le_antisymm ((Int.ofNat_le.mpr (z.2 K ck)).trans_eq ek) (lb H z.1)⟩,
    fun z => ⟨z.1,fun F cf => Int.ofNat_le.mp (z.2.trans_le (lb F cf))⟩⟩

theorem edges_total (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  have he := edge_balance G
  rw [Fintype.card_fin] at he
  rw [Nat.choose_two_right]
  omega

theorem max_iff (p : Params n h t) (G : SimpleGraph (Fin n)) :
    MaximalLocal G ↔ Local G ∧ (G.edgeFinset.card : ℤ) = n.choose 2 - target h t := by
  rw [optimize_iff,min_iff p,local_iff]
  have := edges_total G
  exact and_congr_right fun _ => by omega

theorem attainment (p : Params n h t) :
    ∃ G : SimpleGraph (Fin n), MaximalLocal G := by
  obtain ⟨K,c,e⟩ := witness p
  exact ⟨Kᶜ,(optimize_iff Kᶜ).mpr (by rw [compl_compl,min_iff p]; exact ⟨c,e⟩)⟩

theorem fixed_order (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, Params n h t ∧ (∃ G : SimpleGraph (Fin n), MaximalLocal G) ∧
      (∀ G : SimpleGraph (Fin n), MaximalLocal G ↔
        Local G ∧ (G.edgeFinset.card : ℤ) = n.choose 2 - target h t) ∧
      (∀ G : SimpleGraph (Fin n), MaximalLocal G → Restricted Gᶜ (h-2)) := by
  obtain ⟨k,t,p⟩ := params_exist hn nt
  refine ⟨k,t,p,attainment p,max_iff p,fun G hm => ?_⟩
  have hh := p.height
  have ht := p.pos
  obtain ⟨m,rfl⟩ := (show ∃ m, k = m+2 from ⟨k-2,by omega⟩)
  obtain ⟨hc,he⟩ := (min_iff p Gᶜ).mp ((optimize_iff G).mp hm)
  exact all_equalities Gᶜ m t (by omega) hc p.card_int he
end P29
