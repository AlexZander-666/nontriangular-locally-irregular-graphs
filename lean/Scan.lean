import Translate

/-! A bounded implementation of (6), with uniqueness tested among all minimizers. -/
namespace P29.Scan

open Irregular29

variable {h t B q y : ℤ} {n : ℕ} {x : Vec}

def score (h t q y : ℤ) : ℤ := (2*t-1)*q - t*(h-t) + 2*y*(q-t-2*y)

def parts (q y : ℤ) : Vec := ⟨q-2*y, y, fun _ ↦ 0⟩

def Good (h t q y : ℤ) : Prop := 0 ≤ y ∧ 2*y ≤ q ∧ 0 ≤ score h t q y

def OnlyFirst (n : ℕ) (x : Vec) (q : ℤ) : Prop :=
  x.a = q ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0

theorem score_eq (h t q y : ℤ) : cut h t 0 (parts q y) = score h t q y := by
  simp [cut, parts, accum, weight, score]
  ring

theorem parts_weight (q y : ℤ) : weight 0 (parts q y) = q := by
  simp [parts, weight, accum]

theorem parts_feasible (hy : Good h t q y) : Scalar.Feasible h t 0 (parts q y) := by
  refine ⟨?_, by rw [score_eq]; exact hy.2.2⟩
  simp [Legal, parts]
  obtain ⟨_,_,_⟩ := hy
  omega

theorem lower (hy : Good h t q y) : Scalar.minimum h t ≤ q := by
  simpa only [parts_weight] using Scalar.minimal (parts_feasible hy)

/-- Each split at a minimizer preserves weight and forces positive second coordinate.
The induction measure is the total number of tail parts, ignoring unused coordinates. -/
theorem reduce (ht : 1 ≤ t) (hx : Scalar.Feasible h t n x)
    (hw : weight n x = Scalar.minimum h t) :
    ∃ y, Good h t (Scalar.minimum h t) y ∧ (y = 0 → OnlyFirst n x (Scalar.minimum h t)) := by
  generalize hd : (accum n x.u).toNat = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases hp : ∃ k, k < n ∧ 0 < x.u k
    · obtain ⟨k,hk,hp⟩ := hp
      have hy : Scalar.Feasible h t n (splitAt x k) :=
        ⟨split_legal hx.1 hp, hx.2.trans (split_improves ht hx.1 hp hk).le⟩
      have hl := Scalar.minimal hy
      have he := split_weight x hk
      have hw' : weight n (splitAt x k) = Scalar.minimum h t := by omega
      have hd' : (accum n (splitAt x k).u).toNat < d := by
        have h1 := accum_down x.u k (fun _ a ↦ a) n
        rw [if_pos hk] at h1
        have hn := accum_nonneg _ hy.1.2.2 n
        simp only [splitAt] at hn ⊢
        change accum n (down x.u k) = accum n x.u + (x.u k - 1 - x.u k) at h1
        omega
      obtain ⟨y, hy', he'⟩ := ih _ hd' hy hw' rfl
      refine ⟨y,hy', fun hz ↦ ?_⟩
      have hb : x.b + 1 = 0 := (he' hz).2.1
      have := hx.1.2.1
      omega
    · have hz : ∀ k, k < n → x.u k = 0 := by
        intro k hk
        have hp' : ¬0 < x.u k := fun h ↦ hp ⟨k,hk,h⟩
        have := hx.1.2.2 k
        omega
      have hua := accum_zero x.u n hz
      have hsa := accum_zero (fun i ↦ (x.u i)^2) n (fun i hi ↦ by simp [hz i hi])
      have hqa := accum_zero (fun i ↦ ((i : ℤ)+3)*x.u i) n (fun i hi ↦ by simp [hz i hi])
      have he : weight n x = x.a + 2*x.b := by rw [weight, hqa, add_zero]
      have h1 := hx.1.1
      refine ⟨x.b, ⟨hx.1.2.1, by omega, ?_⟩, fun hb ↦ ⟨by omega,hb,hz⟩⟩
      have hf : score h t (Scalar.minimum h t) x.b = cut h t n x := by
        rw [← hw, cut, hua, hsa, he, score]
        ring
      rw [hf]
      exact hx.2

theorem good_min (ht : 1 ≤ t) (hd : t < h) :
    ∃ y, Good h t (Scalar.minimum h t) y := by
  obtain ⟨n,x,hx,hw⟩ := Scalar.attained_min h t ht hd
  obtain ⟨y,hy,_⟩ := reduce ht hx hw
  exact ⟨y,hy⟩

theorem unique (ht : 1 ≤ t) :
    (∀ n x, Scalar.Feasible h t n x → weight n x = Scalar.minimum h t →
      OnlyFirst n x (Scalar.minimum h t)) ↔
    ∀ y, Good h t (Scalar.minimum h t) y → y = 0 := by
  constructor
  · intro hp y hy
    exact (hp 0 _ (parts_feasible hy) (parts_weight _ _)).2.1
  · intro hp n x hx hw
    obtain ⟨y,hy,he⟩ := reduce ht hx hw
    exact he (hp y hy)

theorem bounds (ht : 1 ≤ t) (hd : t < h) :
    0 ≤ Scalar.minimum h t ∧ Scalar.minimum h t ≤ h-t := by
  obtain ⟨y,hy,hy',_⟩ := good_min ht hd
  refine ⟨by omega, lower (y := 0) ?_⟩
  exact ⟨by omega, by omega, by unfold score; nlinarith⟩

def candidates (h t q : ℤ) : Finset ℕ :=
  (Finset.range (q.toNat/2+1)).filter fun y ↦ 2*(y : ℤ) ≤ q ∧ 0 ≤ score h t q y

def weights (h t : ℤ) : Finset ℕ :=
  (Finset.range ((h-t).toNat+1)).filter fun q ↦ (candidates h t q).Nonempty

def first (h t : ℤ) : ℤ :=
  if hs : (weights h t).Nonempty then (weights h t).min' hs else 0

theorem mem_candidates {a : ℕ} : a ∈ candidates h t q ↔ Good h t q a := by
  simp only [candidates, Finset.mem_filter, Finset.mem_range, Good]
  omega

theorem exists_candidates :
    (candidates h t q).Nonempty ↔ ∃ y, Good h t q y := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,mem_candidates.mp hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y.toNat,mem_candidates.mpr (by rw [Int.toNat_of_nonneg hy.1]; exact hy)⟩

theorem min_mem (ht : 1 ≤ t) (hd : t < h) : (Scalar.minimum h t).toNat ∈ weights h t := by
  obtain ⟨h1,h2⟩ := bounds ht hd
  rw [weights, Finset.mem_filter, Finset.mem_range, exists_candidates, Int.toNat_of_nonneg h1]
  exact ⟨by omega, good_min ht hd⟩

theorem first_eq (ht : 1 ≤ t) (hd : t < h) : first h t = Scalar.minimum h t := by
  have hm := min_mem ht hd
  have hs : (weights h t).Nonempty := ⟨_,hm⟩
  rw [first, dif_pos hs]
  have hl := Finset.min'_le _ _ hm
  have hh := Finset.min'_mem _ hs
  have hx := (Finset.mem_filter.mp hh).2
  obtain ⟨y, hy⟩ := exists_candidates.mp hx
  have hu := lower hy
  have hp := (bounds ht hd).1
  omega

theorem unique_test (ht : 1 ≤ t) (hd : t < h) :
    candidates h t (first h t) = {0} ↔
      ∀ n x, Scalar.Feasible h t n x → weight n x = Scalar.minimum h t →
        OnlyFirst n x (Scalar.minimum h t) := by
  rw [first_eq ht hd, unique ht]
  constructor
  · intro he y hy
    have hm : y.toNat ∈ candidates h t (Scalar.minimum h t) := by
      rw [mem_candidates, Int.toNat_of_nonneg hy.1]
      exact hy
    rw [he, Finset.mem_singleton] at hm
    have := hy.1
    omega
  · intro he
    obtain ⟨y, hy⟩ := good_min ht hd
    have hz := he y hy
    subst y
    ext a
    rw [mem_candidates, Finset.mem_singleton]
    exact ⟨fun ha ↦ by have := he a ha; omega, by rintro rfl; simpa⟩

def test (h t B : ℤ) : Bool :=
  decide ((B+first h t)%2 = 0 ∧ 0 < score h t (first h t) 0 ∧
    candidates h t (first h t) = {0})

theorem test_eq (ht : 1 ≤ t) (hd : t < h) :
    test h t B = true ↔ Scalar.Exceptional h t B := by
  rw [test, decide_eq_true_eq, unique_test ht hd, first_eq ht hd, Scalar.Exceptional]
  have he : score h t (Scalar.minimum h t) 0 =
      cut h t 0 (Scalar.pure (Scalar.minimum h t)) := by
    rw [Scalar.pure_cut, score]
    ring
  rw [he]
  rfl

def answer (h t B : ℤ) : ℤ :=
  (B+first h t+1)/2 + if test h t B then 1 else 0

theorem answer_eq (ht : 1 ≤ t) (hd : t < h) : answer h t B = Scalar.I h t B := by
  rw [answer, first_eq ht hd, Scalar.I]
  have hh := test_eq (B := B) ht hd
  split_ifs <;> tauto

/-- All arithmetic restrictions on the two budgets before class reconstruction. -/
theorem row_budget (ht : 1 ≤ t) (hd : t < h) {q v : ℤ}
    (hq : Scalar.minimum h t ≤ q) (hv : 0 ≤ v) (he : 2 * Scalar.I h t B = B+q+v) :
    q + v = first h t + Scalar.slack h t B ∧
    0 ≤ Scalar.slack h t B ∧ Scalar.slack h t B ≤ 2 ∧
    (v = 0 ∨ v = 1 ∨ v = 2) ∧ q ≤ h-t+2 ∧
    (v = 2 → q = first h t ∧ Scalar.Exceptional h t B) := by
  have hl := (Scalar.bounds h t B ht 0).small
  have hm := (bounds ht hd).2
  have hs : Scalar.slack h t B = 2 * Scalar.I h t B - B - Scalar.minimum h t := rfl
  rw [first_eq ht hd]
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun h2 ↦ ⟨by omega, ?_⟩⟩
  exact (Scalar.two_iff _ _ _).mp (by omega)

end P29.Scan
