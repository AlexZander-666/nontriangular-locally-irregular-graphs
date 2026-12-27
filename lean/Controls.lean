import Tables

/-! Regression controls. Bit i*2+j denotes row i, column j of a two-by-two block.
Bits of the group index, from most significant to least, switch the respective classes. -/
namespace P29.Controls

open P29.Small SimpleGraph

def cell (m i j : ℕ) := (m.testBit (2*i+j)).toNat

def row (m i : ℕ) := cell m i 0 + cell m i 1

def col (m j : ℕ) := cell m 0 j + cell m 1 j

def legal2 (m : ℕ) : Bool :=
  decide (row m 0 = 1 ∧ row m 1 = 1 ∧ col m 0 = 1 ∧ col m 1 = 1)

def matchBlock (m k a b : ℕ) : Bool :=
  decide (∀ i j : Fin 2, cell m i j = cell k ((i.val+a)%2) ((j.val+b)%2))

def match2 (m k g : ℕ) := matchBlock m k (g/2) (g%2)

def ok2 := (List.range 16).filter legal2

def fixed2 (g : ℕ) := ok2.filter fun m ↦ match2 m m g

theorem matrices : ok2 = [6,9] ∧
    ((List.range 16).filter fun m ↦ row m 0 + row m 1 == 2).length = 6 ∧
    row 3 0 + row 3 1 = 2 ∧ legal2 3 = false := by decide +kernel

theorem fixed_pair :
    (List.range 4).map fixed2 = [[6,9],[],[],[6,9]] ∧
    (List.range 4).map (fun g ↦ (fixed2 g).length) = [2,0,0,2] ∧
    (∀ a b : Fin 2, ((List.range 4).filter fun g ↦
      g/2 == a.val && g%2 == b.val).length = 1) := by decide +kernel

theorem double_orbits :
    (∀ i j : Fin 2, cell 9 i j = (if i = j then 1 else 0) ∧
      cell 6 i j = (if i ≠ j then 1 else 0)) ∧
    (∀ i j : Fin 2, cell 9 i j = cell 9 ((i.val+1)%2) ((j.val+1)%2) ∧
      cell 6 i j = cell 6 ((i.val+1)%2) ((j.val+1)%2) ∧ (i.val+1)%2 ≠ i.val) :=
  by decide +kernel

def weight2 := ((List.range 4).map fun g ↦ (fixed2 g).length).sum

theorem normalization :
    weight2 = 4 ∧ weight2 / 4 = 1 ∧
    (∀ m ∈ ok2, ∀ k ∈ ok2, ∃ g : Fin 4, match2 m k g = true) ∧
    weight2 - (fixed2 3).length = 2 ∧ weight2 ≠ 1 ∧ weight2 ≠ 4*4 := by decide +kernel

/-- An outside block contributes to both outer demands but not to the middle. -/
theorem outer_zero {e01 e12 e02 : ℕ} (h0 : e01 + e02 = 2)
    (h1 : e01 + e12 = 4) (h2 : e12 + e02 = 2) : e02 = 0 := by omega

def legal3 (m : ℕ) : Bool :=
  decide (∀ i : Fin 2, row m i = 1 ∧ col (m/16) i = 1 ∧ col m i + row (m/16) i = 2)

def ok3 := (List.range 256).filter legal3

def match3 (m k g : ℕ) : Bool :=
  matchBlock m k (g/4) (g/2%2) && matchBlock (m/16) (k/16) (g/2%2) (g%2)

def fixed3 (g : ℕ) := ok3.filter fun m ↦ match3 m m g

def category (m : ℕ) := m == 58 || m == 197

theorem triple_matrices : ok3 = [58,102,105,150,153,197] := by decide +kernel

theorem triple_pairs :
    ∀ m ∈ ok3, ∀ k ∈ ok3, (∃ g : Fin 8, match3 m k g = true) ↔ category m = category k := by
  rw [triple_matrices]
  decide +kernel

theorem triple_weights :
    (List.range 8).map (fun g ↦ (fixed3 g).length) = [6,2,0,0,2,2,0,4] ∧
    ((List.range 8).map (fun g ↦ (fixed3 g).length)).sum = 16 ∧ 16 / 8 = (2 : ℕ) := by
  unfold fixed3
  rw [triple_matrices]
  decide +kernel

def hue (i : Fin 6) := i.val / 2

def conflict (x y : Fin 6) : Prop :=
  (x.val < 4 ∧ y = x) ∨ (2 ≤ x.val ∧ x.val < 4 ∧ y.val = 5-x.val) ∨
    (4 ≤ x.val ∧ y = x)

theorem inconsistent :
    ¬ Three.Witness (graph 6 8466) (graph 6 4626) hue hue conflict := by
  intro h
  have ha : conflict 2 2 := by unfold conflict; decide +kernel
  have hb : conflict 2 3 := by unfold conflict; decide +kernel
  have he := (Three.pin_consistent _ _ _ _ _ h ha hb).2.1.mp rfl
  exact (by decide : (2 : Fin 6) ≠ 3) he

theorem local_block_witnesses :
    matchBlock 9 9 0 0 = true ∧ matchBlock 9 6 1 0 = true ∧
    matchBlock 9 6 0 0 = false ∧ matchBlock 9 6 0 1 = true ∧
    (∀ i : Fin 6, perm 38310 i = if i.val < 4 then i else
      if i = 4 then 5 else 4) := by decide +kernel

theorem alternative :
    Three.Witness (graph 6 8466) (graph 6 4626) hue hue
      (fun x y ↦ y = perm 38310 x) := by
  have hv : Valid 6 8466 4626 38310 := by decide +kernel
  have h : Function.Injective (perm (n := 6) 38310) := fun x y ↦ hv.1 x y
  have hs := Finite.surjective_of_injective h
  let e : graph 6 8466 ≃g graph 6 4626 :=
    ⟨Equiv.ofBijective _ ⟨h,hs⟩,by
      intro x y
      change edge 4626 (perm 38310 x) (perm 38310 y) = true ↔ edge 8466 x y = true
      rw [hv.2]⟩
  have hc : ∀ x : Fin 6, hue (perm 38310 x) = hue x := by decide +kernel
  exact ⟨e,hc,fun x y he ↦ he.symm⟩

def shade (x : Fin 4) := if x = 0 then 0 else if x = 3 then 2 else 1

theorem impossible :
    ¬ Three.Witness (graph 4 17) (graph 4 33) shade shade (fun _ _ ↦ False) := by
  rintro ⟨e,hc,_⟩
  have forbid : ∀ x y z : Fin 4,
      shade x = shade 0 → shade y = shade 1 → shade z = shade 3 →
      edge 33 x y = true → edge 33 y z = true → False := by decide +kernel
  have ha : (graph 4 17).Adj 0 1 := by change edge 17 0 1 = true; decide +kernel
  have hb : (graph 4 17).Adj 1 3 := by change edge 17 1 3 = true; decide +kernel
  exact forbid _ _ _ (hc 0) (hc 1) (hc 3) (e.map_adj_iff.mpr ha) (e.map_adj_iff.mpr hb)

theorem epsilon_even (h : ℤ) (hk : 4 ≤ h) (he : h%2 = 0) :
    Scan.first h (h-1) = 1 ∧ Scan.test h (h-1) (Extremal.base h (h-1)) = true ∧
    2 * Scan.answer h (h-1) (Extremal.base h (h-1)) - Extremal.base h (h-1) = 3 := by
  have ht : 1 ≤ h-1 := by omega
  have hd : h-1 < h := by omega
  obtain ⟨u,m⟩ := Extremal.min_exists ht (by omega : 1 ≤ h-(h-1))
  obtain ⟨hq,hu,hf⟩ := Extremal.small_min m ht (by omega) (by omega)
  have hp := Extremal.base_mod h (h-1)
  rw [← pow_two, Extremal.sq_mod] at hp
  rw [show h-(h-1) = 1 by omega, mul_one] at hf
  have hq1 : Scan.first h (h-1) = 1 := by
    rw [Scan.first_eq ht hd, Translate.min_eq ht hd m]
    omega
  have hs : Scan.test h (h-1) (Extremal.base h (h-1)) = true := by
    rw [Scan.test_eq ht hd, Translate.exceptional_iff ht hd m]
    exact ⟨by omega, hu, by omega⟩
  exact ⟨hq1,hs,by rw [Scan.answer,hq1,hs,if_pos rfl]; omega⟩

theorem omitted_epsilon :
    Scan.first 4 3 = 1 ∧ Scan.answer 4 3 17 = 10 ∧
    (17 + Scan.first 4 3 + 1)/2 = 9 ∧ (17 + Scan.first 4 3 + 1)/2 ≠ Scan.answer 4 3 17 :=
  by decide +kernel

/-- Direct use of the three-row checker. None of the six vertices has a unique color. -/
def part6 (i : Fin 6) : Three.Part :=
  if i.val < 2 then .a else if i.val < 4 then .b else .z

def emptyRow : Three.Row (Y := Fin 6) part6 .fixed := fun x ↦ x.val

theorem vacant (x : {i // part6 i = .fixed}) (y : Fin 6) (_ : hue y = hue x.val) :
    y = emptyRow x := by
  have h := x.property
  unfold part6 at h
  split_ifs at h

local instance graphAdj (n m : ℕ) : DecidableRel (graph n m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (edge m i j = true))

local instance pinCheck : DecidableRel conflict := by
  intro x y
  unfold conflict
  infer_instance

theorem search_conflict :
    Three.search (graph 6 8466) (graph 6 4626) hue hue conflict emptyRow = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h ↦ inconsistent ((Three.search_correct _ _ _ _ _ emptyRow vacant).mp h)

theorem search_alternative :
    Three.search (graph 6 8466) (graph 6 4626) hue hue (fun _ _ ↦ False) emptyRow = true := by
  rw [Three.search_correct _ _ _ _ _ emptyRow vacant]
  obtain ⟨f, h, _⟩ := alternative
  exact ⟨f,h,fun _ _ hf ↦ hf.elim⟩

/-- Full numbering test for the six solutions, with labels 0,...,3 on AB, then 4,...,7 on BC. -/
def tripleInc (i : ℕ) (x : Fin 6) : ℤ :=
  (if i/2 = x.val then 1 else 0) + (if 2 + 2*(i/4) + i%2 = x.val then 1 else 0)

def requests (x : Fin 6) : ℤ := if 2 ≤ x.val ∧ x.val ≤ 3 then 2 else 1

theorem six : DP.count tripleInc (List.range 8) requests = 6 := by decide +kernel

def sixRanks : DP.Choice tripleInc (List.range 8) requests ≃ Fin 6 :=
  (DP.coding tripleInc (List.range 8) List.nodup_range requests).trans (finCongr six)

theorem six_inverse :
    (∀ i, sixRanks (sixRanks.symm i) = i) ∧
    (∀ s, sixRanks.symm (sixRanks s) = s) :=
  ⟨sixRanks.apply_symm_apply, sixRanks.symm_apply_apply⟩

def chosen (m : ℕ) := (Finset.range 8).filter fun i ↦ m.testBit i

theorem six_choices :
    ∀ m ∈ ok3, (∑ i ∈ chosen m, tripleInc i) = requests := by
  rw [triple_matrices]
  decide +kernel

theorem indexed4 (G : SimpleGraph (Fin 4)) :
    (∃ r i, Nonempty ((Profiles.build param4 r i).val ≃g G)) ↔
      Nonempty (G ≃g graph 4 11) :=
  (Profiles.exhaustive param4 G).symm.trans (iso4 G)

theorem indexed5 (G : SimpleGraph (Fin 5)) :
    (∃ r i, Nonempty ((Profiles.build param5 r i).val ≃g G)) ↔
      Nonempty (G ≃g graph 5 95) ∨ Nonempty (G ≃g graph 5 222) :=
  (Profiles.exhaustive param5 G).symm.trans (iso5 G)

theorem two_shifts (e : Equiv.Perm (Fin 2)) :
    ∃! a : Fin 2, ∀ i : Fin 2, (e i).val = (i.val+a.val)%2 := by
  have hn : e 0 ≠ e 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
  refine ⟨e 0, ?_, ?_⟩
  · intro i
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl|rfl <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
  · intro a ha
    have := ha 0
    simp only [Fin.val_zero] at this
    omega

theorem two_commute (e f : Equiv.Perm (Fin 2)) : e.trans f = f.trans e := by
  obtain ⟨i,hi,_⟩ := two_shifts e
  obtain ⟨j,hj,_⟩ := two_shifts f
  apply Equiv.ext
  intro k
  apply Fin.ext
  change (f (e k)).val = (e (f k)).val
  rw [hj,hi,hi,hj]
  omega

theorem conjugate_singleton (e f : Equiv.Perm (Fin 2)) :
    (∃ p : Equiv.Perm (Fin 2), p.trans e = f.trans p) ↔ e = f := by
  constructor
  · rintro ⟨p,h⟩
    rw [two_commute p e] at h
    apply Equiv.ext
    intro x
    exact p.injective (DFunLike.congr_fun h x)
  · rintro rfl
    exact ⟨e,rfl⟩

theorem singleton_blocks :
    (∀ i : Fin 4, shade (perm 216 i) = shade i) ∧
    (∀ i : Fin 4, shade i = 1 → edge 17 0 i = edge 33 0 i) ∧
    (∀ i : Fin 4, shade i = 1 → edge 17 i 3 = edge 33 (perm 216 i) 3) := by
  decide +kernel

theorem complete_six :
    DP.feasible tripleInc (List.range 8) requests = ok3.toFinset.image chosen := by
  have hc : (DP.feasible tripleInc (List.range 8) requests).card = 6 := by
    rw [← DP.count_eq_card List.nodup_range, six]
  have ho : (ok3.toFinset.image chosen).card = 6 := by
    rw [triple_matrices]
    decide +kernel
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro s hs
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hs
  rw [DP.feasible, Finset.mem_filter, Finset.mem_powerset, List.toFinset_range]
  exact ⟨Finset.filter_subset _ _, six_choices m (List.mem_toFinset.mp hm)⟩

end P29.Controls
