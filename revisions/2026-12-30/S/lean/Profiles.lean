import Optimum
import Row
open SimpleGraph Finset P29.Orbits
open scoped Classical
noncomputable section
namespace P29.Profiles
variable {n h t : ℕ}
local instance (priority := 2000) decP {V : Type} [Fintype V] (G : SimpleGraph V) :
    DecidableRel G.Adj := decAdj G

def label (i : Fin n) : ℕ := i.val + 1
theorem inj : Function.Injective (@label n) :=
  fun _ _ e => Fin.ext (Nat.add_right_cancel e)

def color (H : SimpleGraph (Fin n)) (x : Fin n) : Fin n :=
  ⟨H.degree x,by simpa using H.degree_lt_card_verts x⟩
def prof (H : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter fun x => color H x = i).card
theorem prof_eq (H : SimpleGraph (Fin n)) (i : Fin n) :
    prof H i = (fibre H (label i)).card := by
  simp [prof, color, fibre, label, Fin.ext_iff]

theorem prof_vol (H : SimpleGraph (Fin n)) :
    (∑ i, (prof H i : ℤ) * i.val) = 2 * (H.edgeFinset.card : ℤ) := by
  have he : ∀ i : Fin n, prof H i * i.val =
      ∑ x ∈ univ with color H x = i, H.degree x :=
    fun i => (sum_const_nat fun x hx => congrArg Fin.val (mem_filter.mp hx).2).symm
  have he' := (sum_congr rfl fun i _ => he i).trans
    ((sum_fiberwise univ (color H) (fun x => H.degree x)).trans
      H.sum_degrees_eq_twice_card_edges)
  exact_mod_cast he'

def extend (s : Fin n → ℕ) (j : ℕ) : ℤ :=
  if hy : 1 ≤ j ∧ j ≤ n then (s ⟨j-1,by omega⟩ : ℤ) else 0

theorem extended (H : SimpleGraph (Fin n)) : extend (prof H) = size H := by
  funext j
  unfold extend
  split
  · rename_i hj
    rw [prof_eq,label,Nat.sub_add_cancel hj.1]
    rfl
  · rename_i hj
    have hzero : fibre H j = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hx' := (mem_filter.mp hx).2
      have hlt := H.degree_lt_card_verts x
      rw [Fintype.card_fin] at hlt
      omega
    simp [size,hzero]

theorem mass (H : SimpleGraph (Fin n)) : ∑ i, prof H i = n := by
  simpa [prof] using sum_card_fiberwise_eq_card_filter univ univ (color H)

def profIso {H K : SimpleGraph (Fin n)} (e : H ≃g K) (i : Fin n) :
    {x // color H x = i} ≃ {x // color K x = i} :=
  e.toEquiv.subtypeEquiv fun x => by simp [color,Fin.ext_iff,e.degree_eq]

theorem iso_prof {H K : SimpleGraph (Fin n)} (e : H ≃g K) : prof H = prof K := by
  funext i
  simpa [Fintype.card_subtype,prof] using Fintype.card_congr (profIso e i)

def classEquiv (H : SimpleGraph (Fin n)) (i : Fin n) :
    {x // color H x = i} ≃ Fin (prof H i) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; rfl)

def standardize (H : SimpleGraph (Fin n)) : Point (prof H) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i => (classEquiv H i).symm).trans
    (Equiv.sigmaFiberEquiv (color H))

theorem standardize_color (H : SimpleGraph (Fin n)) (x : Point (prof H)) :
    color H (standardize H x) = x.1 := ((classEquiv H x.1).symm x.2).property

open Irregular29

def lv (s : ℕ → ℤ) (k : ℕ) : Vec :=
  ⟨(k : ℤ)+1-s (k+1), (k : ℤ)-s k, fun i => ((k-1-i : ℕ) : ℤ)-s (k-1-i)⟩
def uv (s : ℕ → ℤ) (h : ℕ) : Vec :=
  ⟨s (h+1),s (h+2),fun i => s (h+(i+3))⟩

def tests (s : Fin n → ℕ) (h t : ℕ) : Prop :=
  let k := h-2
  let f := extend s
  let x := lv f k
  let y := uv f h
  let v := weight n y
  let z := cut h t k x
  let X := (t : ℤ)+x.a+x.b+accum k x.u
  v ≤ z ∧ (z-v)%2 = 0 ∧
  weight k x + v = Scalar.minimum h t + Scalar.slack h t (base h t) ∧
  (Rows X (f h) v y ∧ ∀ i, i < n → y.u i = 0) ∧
  (∀ i, i < k → 0 < x.u i → (i : ℤ)+3+v ≤ 4 ∧
    (i ≠ 0 → i = 1 ∧ v = 0 ∧ x.u i = 1)) ∧
  (v = 2 → x.a = weight k x ∧ x.b = 0 ∧ ∀ i, i < k → x.u i = 0)

theorem score_parity (H : SimpleGraph (Fin n)) (h : ℕ) (t : ℤ) (hn : (Fintype.card (Fin n) : ℤ) = (∑ i ∈ range h, (i : ℤ)) + t) :
    (score H h t - excess H h) % 2 = 0 := by
  have hs (a : ℤ) : a^2 % 2 = a % 2 := Extremal.sq_mod _
  have hs' : (∑ i ∈ range h, deficit H i ^ 2) % 2 = total H h % 2 := by
    unfold total
    have eq (m : ℕ) : (∑ i ∈ range m, deficit H i ^ 2) % 2 =
        (∑ i ∈ range m, deficit H i) % 2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,sum_range_succ,Int.add_emod,hs,ih,← Int.add_emod]
    exact eq h
  have hb := budget H h t hn
  have he := Extremal.base_mod h t
  rw [Translate.base_eq,sub_mul,one_mul] at he
  have hx := hs (t+total H h)
  unfold score
  omega

structure Good (h t : ℕ) (s : Fin n → ℕ) : Prop where
  capacity : ∀ i, s i ≤ label i
  mass : ∑ i, s i = n
  vol : (∑ i, (s i : ℤ) * i.val) = 2 * target h t
  test : tests s h t

abbrev Profile (n h t : ℕ) := {s : Fin n → ℕ // Good h t s}

instance : Finite (Profile n h t) := by
  let code (s : Profile n h t) : Fin n → Fin (n+1) :=
    fun i => ⟨s.val i,by have := s.property.capacity i; unfold label at this; omega⟩
  exact Finite.of_injective code fun _ _ eq =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun eq i))

theorem good (p : Params n h t) {H : SimpleGraph (Fin n)} (hm : MinDeletion H) :
    Good h t (prof H) := by
  have hh := p.height
  have ht := p.pos
  obtain ⟨k,rfl⟩ := (show ∃ k, h = k+2 from ⟨h-2,by omega⟩)
  obtain ⟨cl,he⟩ := (min_iff p H).mp hm
  refine ⟨fun i => (prof_eq H i).trans_le (P29.capacity H cl _), mass H,
    (prof_vol H).trans (congrArg (2*·) he),?_⟩
  have r := all_equalities H k t (by omega) cl p.card_int he
  have hp := score_parity H (k+2) t p.card_int
  have hf := cut_bound H cl (k+2) t p.card_int
  have hb := budget H (k+2) t p.card_int
  have hx := high_card H (k+2) t p.card_int
  have hv := upper_weight H (k+2)
  have hl : lv (size H) k = lowerVec H k := by simp [lv,lowerVec,deficit]
  have hu : uv (size H) (k+2) = upperVec H (k+2) := rfl
  simp only [tests,extended,Nat.add_sub_cancel,hl,hu]
  unfold Restricted at r
  rw [P29.mass] at hx
  simp only [Fintype.card_fin] at hv r
  simp only [hx, hv,score_vec,weighted,← add_assoc] at r hf hp hb
  unfold target at he
  exact ⟨hf,hp,by unfold Scalar.slack;omega,r⟩

theorem characterization (p : Params n h t) (H : SimpleGraph (Fin n)) :
    MinDeletion H ↔ Cluster H ∧ Good h t (prof H) :=
  ⟨fun hm => ⟨hm.1, good p hm⟩,
    fun hh => (min_iff p H).mpr ⟨hh.1, by
      have := (prof_vol H).symm.trans hh.2.vol
      omega⟩⟩

def need (s : Fin n → ℕ) (i : Fin n) := label i - s i
abbrev Real (s : Fin n → ℕ) := Row s (need s)
abbrev Orb (s : Fin n → ℕ) := Quotient (MulAction.orbitRel (Gamma s) (Real s))
abbrev Tagged (n h t : ℕ) := Σ s : Profile n h t, Orb s.1
abbrev Opt (n : ℕ) := {G : SimpleGraph (Fin n) // MaximalLocal G}
def rel (n : ℕ) : Setoid (Opt n) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
abbrev Types (n : ℕ) := Quotient (rel n)
def N (n : ℕ) := Nat.card (Types n)

def opp {G H : SimpleGraph (Fin n)} (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [SimpleGraph.compl_adj, e.map_rel_iff]

theorem cluster_pull {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V}
    {K : SimpleGraph W} (e : K ≃g H) (hc : Cluster H) : Cluster K :=
  fun x y ne eq => e.map_rel_iff.mp (hc _ _ (e.injective.ne ne)
    ((e.degree_eq x).trans (eq.trans (e.degree_eq y).symm)))

def reorder (s : Profile n h t) : Fin n ≃ Point s.1 :=
  Fintype.equivOfCardEq (by simp [Point,Fintype.card_sigma,s.property.mass])

theorem profile_transport {s : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    {K : SimpleGraph (Point s)} (e : G ≃g K)
    (hc : ∀ x, K.degree x + 1 = label x.1) : prof G = s := by
  have he (x) : color G x = (e x).1 := inj (by
    change G.degree x + 1 = _
    rw [← e.degree_eq x, hc])
  funext i
  let f : {x // color G x = i} ≃ {x : Point s // x.1 = i} :=
    e.toEquiv.subtypeEquiv fun x => by rw [he];rfl
  let g : {x : Point s // x.1 = i} ≃ Fin (s i) :=
    { toFun := fun x => x.2 ▸ x.val.2
      invFun := fun y => ⟨⟨i,y⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,y⟩,e⟩; change j = i at e; subst j;rfl
      right_inv := fun _ => rfl }
  simpa [prof,Fintype.card_subtype] using Fintype.card_congr (f.trans g)
end P29.Profiles
