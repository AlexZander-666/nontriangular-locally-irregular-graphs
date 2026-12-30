import SmallGraphs

namespace P29.Small
open SimpleGraph Finset
attribute [local instance 2100] classicalAdj

variable {n b e : ℕ}

theorem labelled (l : Law n b) (hx : Exact n e) :
    Nat.card {G : SimpleGraph (Fin n) // MaximalLocal G} = (winners n b e).length := by
  let D := (winners n b e).toFinset
  let f : ↥D → {G : SimpleGraph (Fin n) // MaximalLocal G} :=
    fun a ↦ ⟨graph n a.val, ((selected hx _).mp (List.mem_toFinset.mp a.property)).2⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Subtype.ext
      exact injective l _ _ ((selected hx _).mp (List.mem_toFinset.mp i.property)).1
        ((selected hx _).mp (List.mem_toFinset.mp j.property)).1 (congrArg Subtype.val hij)
    · rintro ⟨G,hG⟩
      obtain ⟨m,⟨hm,he⟩,_⟩ := (exhaust l hx G).mp hG
      exact ⟨⟨m,List.mem_toFinset.mpr hm⟩,Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

def perm (p : ℕ) (x : Fin n) : Fin n :=
  ⟨p / n^x.val % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def Valid (n m r p : ℕ) : Prop :=
  (∀ x y : Fin n, perm p x = perm p y → x = y) ∧
  ∀ x y : Fin n, edge r (perm p x) (perm p y) = edge m x y

instance validDecision (n m r p : ℕ) : Decidable (Valid n m r p) := by unfold Valid; infer_instance

theorem valid_iso {m r p : ℕ} (hv : Valid n m r p) :
    Nonempty (graph n m ≃g graph n r) := by
  have h : Function.Injective (perm (n := n) p) := fun x y ↦ hv.1 x y
  have hs := Finite.surjective_of_injective h
  refine ⟨⟨Equiv.ofBijective _ ⟨h,hs⟩,?_⟩⟩
  intro x y
  change edge r (perm p x) (perm p y) = true ↔ edge m x y = true
  rw [hv.2]

def counts (n m : ℕ) (i : ℕ) : ℕ :=
  (univ.filter fun x : Fin n ↦ n - 1 - deg n m x + 1 = i).card

theorem counts_eq (n m i : ℕ) : (counts n m i : ℤ) = size (graph n m)ᶜ i := by
  unfold counts size fibre
  simp only [deg_eq, degree_compl, Fintype.card_fin]

theorem distinct5 : ¬ Nonempty (graph 5 95 ≃g graph 5 222) := by
  rintro ⟨f⟩
  have hx : deg 5 95 0 = 4 := by decide +kernel
  have hy : ∀ i, deg 5 222 i ≠ 4 := by decide +kernel
  apply hy (f 0)
  rw [deg_eq, f.degree_eq, ← deg_eq, hx]

theorem iso_invariant {G H : SimpleGraph (Fin n)} (f : G ≃g H) (h : MaximalLocal G) :
    MaximalLocal H := by
  refine ⟨?_, fun F hf ↦ (h.2 F hf).trans_eq f.card_edgeFinset_eq⟩
  intro x y hxy he
  exact h.1 (f.symm x) (f.symm y) (f.symm.map_adj_iff.mpr hxy)
    ((f.symm.degree_eq x).trans (he.trans (f.symm.degree_eq y).symm))

abbrev Entry := ℕ × ℕ × ℕ

theorem select_rep (l : Law n b) (hx : Exact n e) (table : List Entry)
    (cover : winners n b e = table.map Prod.fst)
    (valid : ∀ a ∈ table, Valid n a.1 a.2.1 a.2.2)
    (G : SimpleGraph (Fin n)) (hg : MaximalLocal G) :
    ∃ a ∈ table, Nonempty (G ≃g graph n a.2.1) := by
  obtain ⟨m,⟨hm,hg'⟩,_⟩ := (exhaust l hx G).mp hg
  rw [cover, List.mem_map] at hm
  obtain ⟨a,ha,rfl⟩ := hm
  subst G
  exact ⟨a,ha,valid_iso (valid a ha)⟩

def table3 : List (ℕ × ℕ × ℕ) := [
  (3, 3, 21),
  (5, 3, 19),
  (6, 3, 7)]

def table4 : List (ℕ × ℕ × ℕ) := [
  (11, 11, 228),
  (21, 11, 225),
  (38, 11, 201),
  (56, 11, 57)]

def table5 : List (ℕ × ℕ × ℕ) := [
  (95, 95, 2930),
  (111, 95, 2910),
  (123, 95, 2710),
  (159, 95, 2926),
  (183, 95, 2902),
  (189, 95, 2702),
  (207, 95, 2430),
  (215, 95, 2426),
  (219, 95, 2230),
  (221, 95, 2226),
  (222, 222, 2930),
  (303, 95, 2886),
  (311, 95, 2882),
  (318, 95, 2642),
  (335, 95, 2410),
  (359, 95, 2386),
  (363, 95, 2170),
  (365, 222, 2910),
  (366, 95, 2146),
  (407, 95, 2402),
  (423, 95, 2382),
  (435, 222, 2902),
  (437, 95, 2154),
  (438, 95, 2134),
  (459, 95, 1210),
  (469, 95, 1202),
  (486, 95, 1142),
  (504, 222, 742),
  (571, 95, 2586),
  (573, 95, 2582),
  (574, 95, 2542),
  (603, 95, 2110),
  (619, 95, 2070),
  (627, 222, 2710),
  (633, 95, 1986),
  (634, 95, 1946),
  (669, 95, 2102),
  (685, 222, 2702),
  (693, 95, 2054),
  (697, 95, 1982),
  (700, 95, 1934),
  (715, 95, 1110),
  (725, 95, 1102),
  (742, 222, 1142),
  (760, 95, 742),
  (798, 222, 2642),
  (814, 95, 2022),
  (822, 95, 2014),
  (826, 95, 1922),
  (828, 95, 1914),
  (843, 95, 1070),
  (853, 222, 1202),
  (870, 95, 1022),
  (888, 95, 722),
  (907, 222, 1210),
  (917, 95, 1054),
  (934, 95, 1014),
  (952, 95, 714),
  (963, 95, 586),
  (965, 95, 582),
  (966, 95, 542),
  (969, 95, 486),
  (970, 95, 446),
  (977, 95, 482),
  (980, 95, 434),
  (984, 95, 242),
  (994, 95, 422),
  (996, 95, 414),
  (1000, 95, 222),
  (1008, 95, 214)]

theorem cover3 : winners 3 3 2 = table3.map Prod.fst := by decide +kernel
theorem cover4 : winners 4 6 3 = table4.map Prod.fst := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem cover5 : winners 5 10 6 = table5.map Prod.fst := by decide +kernel

theorem valid3 : ∀ a ∈ table3, Valid 3 a.1 a.2.1 a.2.2 := by decide +kernel
theorem valid4 : ∀ a ∈ table4, Valid 4 a.1 a.2.1 a.2.2 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem valid5 : ∀ a ∈ table5, Valid 5 a.1 a.2.1 a.2.2 := by decide +kernel

theorem num3 : Nat.card {G : SimpleGraph (Fin 3) // MaximalLocal G} = 3 := by
  rw [labelled law3 exact3, cover3]
  decide +kernel

theorem num4 : Nat.card {G : SimpleGraph (Fin 4) // MaximalLocal G} = 4 := by
  rw [labelled law4 exact4, cover4]
  decide +kernel

theorem num5 : Nat.card {G : SimpleGraph (Fin 5) // MaximalLocal G} = 70 := by
  rw [labelled law5 exact5, cover5]
  decide +kernel

theorem iso3 (G : SimpleGraph (Fin 3)) :
    MaximalLocal G ↔ Nonempty (G ≃g graph 3 3) := by
  constructor
  · intro hg
    obtain ⟨a,ha,hf⟩ := select_rep law3 exact3 table3 cover3 valid3 G hg
    have hs : ∀ a ∈ table3, a.2.1 = 3 := by decide +kernel
    rwa [hs a ha] at hf
  · rintro ⟨f⟩
    exact iso_invariant f.symm ((exact3 _).mpr ((wins_iff 3 2 3).mp (by decide +kernel)))

theorem iso4 (G : SimpleGraph (Fin 4)) :
    MaximalLocal G ↔ Nonempty (G ≃g graph 4 11) := by
  constructor
  · intro hg
    obtain ⟨a,ha,hf⟩ := select_rep law4 exact4 table4 cover4 valid4 G hg
    have hs : ∀ a ∈ table4, a.2.1 = 11 := by decide +kernel
    rwa [hs a ha] at hf
  · rintro ⟨f⟩
    exact iso_invariant f.symm ((exact4 _).mpr ((wins_iff 4 3 11).mp (by decide +kernel)))

theorem iso5 (G : SimpleGraph (Fin 5)) :
    MaximalLocal G ↔ Nonempty (G ≃g graph 5 95) ∨ Nonempty (G ≃g graph 5 222) := by
  constructor
  · intro hg
    obtain ⟨a,ha,hf⟩ := select_rep law5 exact5 table5 cover5 valid5 G hg
    have hs : ∀ a ∈ table5, a.2.1 = 95 ∨ a.2.1 = 222 := by decide +kernel
    rcases hs a ha with h|h
    · left; rwa [h] at hf
    · right; rwa [h] at hf
  · intro hw
    rcases hw with hw|hw
    · obtain ⟨f⟩ := hw
      exact iso_invariant f.symm ((exact5 _).mpr ((wins_iff 5 6 95).mp (by decide +kernel)))
    · obtain ⟨f⟩ := hw
      exact iso_invariant f.symm ((exact5 _).mpr ((wins_iff 5 6 222).mp (by decide +kernel)))

theorem row_sizes :
    (List.range 3).map (fun i ↦ counts 3 3 (i+1)) = [1,2,0] ∧
    (List.range 4).map (fun i ↦ counts 4 11 (i+1)) = [1,0,3,0] ∧
    (List.range 5).map (fun i ↦ counts 5 222 (i+1)) = [0,2,3,0,0] ∧
    (List.range 5).map (fun i ↦ counts 5 95 (i+1)) = [1,1,2,1,0] := by decide +kernel

theorem split5 :
    (table5.filter fun a ↦ a.2.1 == 222).length = 10 ∧
    (table5.filter fun a ↦ a.2.1 == 95).length = 60 ∧
    10^2 + 60^2 = (3700 : ℕ) ∧ 2*10*60 = (1200 : ℕ) := by decide +kernel

theorem pair5 {a b : Entry} (ha : a ∈ table5) (hb : b ∈ table5) :
    Nonempty (graph 5 a.1 ≃g graph 5 b.1) ↔ a.2.1 = b.2.1 := by
  obtain ⟨ea⟩ := valid_iso (valid5 a ha)
  obtain ⟨eb⟩ := valid_iso (valid5 b hb)
  have hs : ∀ z ∈ table5, z.2.1 = 95 ∨ z.2.1 = 222 := by decide +kernel
  constructor
  · rintro ⟨f⟩
    have he : Nonempty (graph 5 a.2.1 ≃g graph 5 b.2.1) :=
      ⟨(ea.symm.trans f).trans eb⟩
    rcases hs a ha with h|h <;> rcases hs b hb with k|k <;> rw [h,k] at he ⊢
    · exact (distinct5 he).elim
    · exact (distinct5 (he.map fun g ↦ g.symm)).elim
  · intro h
    rw [h] at ea
    exact ⟨ea.trans eb.symm⟩

end P29.Small
