import Widths41

/-! Prefix subtraction on the numerical list, independent of graph realisation. -/
namespace P29.Profiles
open Orbits Finset
open scoped Classical
noncomputable section
variable {n h t : ℕ}

/-- The position of deficit j = h-i is j-3 in the tail of lv. -/
theorem numerical_full_prefix (s : Profile n h t) (i : ℕ) (hi : i ≤ h-5) :
    extend s.val i = (i : ℤ) := by
  by_cases hz : i = 0
  · simp [hz, extend]
  have hz' := (tail_small s (h-2-1-i)).2.2.2 (by omega)
  simp only [low, lv, show h-2-1-(h-2-1-i) = i by omega] at hz'
  omega

/-- An arbitrary array of total mass n suffices. The extension by zero also forces k ≤ n. -/
theorem subtract_full_prefix (s : Fin n → ℕ) (k : ℕ) (total : ∑ i, s i = n)
    (full : ∀ i ≤ k, extend s i = (i : ℤ)) :
    Fintype.card (Point (aSize s (need s))) + T (k+1) ≤ n := by
  have kn : k ≤ n := by
    by_contra! hn
    have hk := full k le_rfl
    rw [extend, dif_neg (by omega)] at hk
    omega
  let a : Active s (need s) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let b : Fin k ↪ Fin n := Fin.castLEEmb kn
  have filled (i : Fin k) : s (b i) = i.val+1 := by
    have e := full (label (b i)) (by change i.val + 1 ≤ k; omega)
    rw [extend_at] at e
    exact_mod_cast e
  have separate : Disjoint (univ.map a) (univ.map b) := by
    apply disjoint_left.mpr
    intro i ha hb
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    obtain ⟨y, _, he⟩ := mem_map.mp hb
    have pos : 0 < need s (a x) := x.property.2
    rw [← he, need, filled] at pos
    simp [show label (b y) = y.val+1 from rfl] at pos
  have pref : (∑ i ∈ univ.map b, s i) = T (k+1) := by
    rw [sum_map, T, sum_range_succ', add_zero]
    simp only [filled, Fin.sum_univ_eq_sum_range (fun i ↦ i+1)]
  have act : Fintype.card (Point (aSize s (need s))) = ∑ i ∈ univ.map a, s i := by
    rw [sum_map]
    simp only [Point, Fintype.card_sigma, Fintype.card_fin, aSize, a,
      Function.Embedding.coeFn_mk]
  rw [act, ← pref, ← sum_union separate]
  exact (sum_le_sum_of_subset (subset_univ _)).trans_eq total

/-- Manuscript T_(max(0,h-5)) is P29.T (h-5+1). No witness of a completion is used. -/
theorem numerical_triangular_mass (s : Profile n h t) :
    Fintype.card (Point (aSize s.val (need s.val))) ≤ n - T (h-5+1) := by
  have bound := subtract_full_prefix s.val (h-5) s.property.mass (numerical_full_prefix s)
  omega

/-- Raw list version. Neither Good.vol nor the score, parity or upper shape is needed.
The final hypothesis only says that no positive deficit of size at least five occurs. -/
theorem raw_triangular_mass (s : Fin n → ℕ) (h : ℕ) (total : ∑ i, s i = n)
    (cap : ∀ i, s i ≤ label i)
    (tail : ∀ j, 5 ≤ j → j < h → (↑(h-j : ℕ) : ℤ) - extend s (h-j) ≤ 0) :
    Fintype.card (Point (aSize s (need s))) + T (h-5+1) ≤ n := by
  apply subtract_full_prefix s (h-5) total
  intro i hi
  by_cases z : i = 0
  · simp [z,extend]
  have lo := tail (h-i) (by omega) (by omega)
  rw [show h-(h-i) = i by omega] at lo
  unfold extend at lo ⊢
  split
  · rename_i hi'
    have hc := cap ⟨i-1,by omega⟩
    simp only [label] at hc
    rw [dif_pos hi'] at lo
    omega
  · rename_i hbad
    rw [dif_neg hbad] at lo
    omega

/-- The last at most five summands of T (h+1) are each at most h. -/
theorem triangular_linear (p : Params n h t) :
    n - T (h-5+1) < 5*h := by
  let k := h-5+1
  have hn : n < T (h+1) := by
    rw [T, sum_range_succ]
    exact p.card.trans_lt
      (Nat.add_lt_add_left p.lt _)
  have sub : range k ⊆ range (h+1) := range_mono (by unfold k; omega)
  have add := sum_sdiff sub (f := fun i ↦ i)
  have b := sum_le_card_nsmul (range (h+1) \ range k) (fun i ↦ i) h
    (fun i hi ↦ Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hi).1))
  rw [smul_eq_mul,card_sdiff_of_subset sub,card_range,card_range] at b
  have le := b.trans (Nat.mul_le_mul_right h (show h+1-k ≤ 5 by unfold k; omega))
  have hh := p.height
  change n - T k < 5*h
  unfold T at *
  omega

/-- Numerical active counts below h and from h upwards, split by displacement. -/
theorem active_split (p : Params n h t) (s : Profile n h t) :
    let J := Width.active (extend s.val) n
    let a := (J.filter (· < h)).card
    let b := (J.filter (h ≤ ·)).card
    (excessOf s = 0 → a ≤ 4 ∧ b ≤ 1) ∧
    (excessOf s = 1 → a ≤ 3 ∧ b ≤ 2) ∧
    (excessOf s = 2 → a ≤ 1 ∧ b ≤ 2) := by
  let J := Width.active (extend s.val) n
  have lowSpan : J.filter (· < h) ⊆ Icc (h+(excessOf s).toNat-4) (h-1) := by
    intro i hi
    obtain ⟨j,lt⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp (numerical_span p s j)).1,by omega⟩
  have highSpan : J.filter (h ≤ ·) ⊆ Icc h (h+(excessOf s).toNat) := by
    intro i hi
    obtain ⟨j,ge⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨ge,(mem_Icc.mp (numerical_span p s j)).2⟩
  have a := card_le_card lowSpan
  have b := card_le_card highSpan
  rw [Nat.card_Icc] at a b
  have hh := p.height
  refine ⟨fun v ↦ ?_,fun v ↦ ?_,fun v ↦ ?_⟩
  · rw [v] at a b
    exact ⟨a.trans (by omega), b.trans (by omega)⟩
  · rw [v] at a b
    exact ⟨a.trans (by omega), b.trans (by omega)⟩
  · rw [v] at lowSpan highSpan
    have pure : (low s).b = 0 := (s.property.test.2.2.2.2.2 v).2.1
    have full : extend s.val (h-2) = ↑(h-2 : ℕ) := by
      simp only [low,lv] at pure
      omega
    have below : J.filter (· < h) ⊆ {h-1} := by
      intro i hi
      have lo := (mem_Icc.mp (lowSpan hi)).1
      have lt := (mem_filter.mp hi).2
      have ne : i ≠ h-2 := by
        intro eq; subst i
        exact (mem_filter.mp (mem_filter.mp hi).1).2.2.ne full
      exact mem_singleton.mpr (by omega)
    have r := s.property.test.2.2.2.1.1
    change Irregular29.Rows _ _ (excessOf s) _ at r
    rw [v] at r
    have z : ∃ k : ℕ, (k = h+1 ∨ k = h+2) ∧ extend s.val k = 0 := by
      simp only [Irregular29.Rows,uv] at r
      by_cases e : extend s.val (h+1) = 0
      · exact ⟨h+1,Or.inl rfl,e⟩
      exact ⟨h+2,Or.inr rfl,by omega⟩
    obtain ⟨k,hk,hz⟩ := z
    have above : J.filter (h ≤ ·) ⊆ (Icc h (h+2)).erase k := by
      intro i hi
      have ne : i ≠ k := by
        intro eq; subst i
        exact (mem_filter.mp (mem_filter.mp hi).1).2.1.ne hz.symm
      exact mem_erase.mpr ⟨ne,highSpan hi⟩
    have ub := card_le_card above
    rw [card_erase_of_mem (mem_Icc.mpr (by omega)),Nat.card_Icc] at ub
    exact ⟨(card_le_card below).trans (by simp),ub.trans (by omega)⟩

end
end P29.Profiles
