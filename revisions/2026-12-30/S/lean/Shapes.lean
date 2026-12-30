import Std

/-!
Finite integral deficit vectors for the support bound in problem 29.
Index k of the tail denotes the coefficient of the part (k+3).
All signs and the cut functional are evaluated over the integers.
-/

namespace Irregular29

def accum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => accum n f + f n

def down (u : Nat → Int) (k i : Nat) : Int :=
  if i = k then u i - 1 else u i

theorem accum_down (u : Nat → Int) (k : Nat) (f : Nat → Int → Int) (n : Nat) :
    accum n (fun i ↦ f i (down u k i)) =
      accum n (fun i ↦ f i (u i)) +
        (if k < n then f k (u k - 1) - f k (u k) else 0) := by
  induction n <;> grind [accum, down]

theorem accum_nonneg (u : Nat → Int) (hu : ∀ i, 0 ≤ u i) (n : Nat) :
    0 ≤ accum n u := by
  induction n <;> grind [accum]

structure Vec where
  a : Int
  b : Int
  u : Nat → Int

def Legal (x : Vec) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ ∀ i, 0 ≤ x.u i

def weight (n : Nat) (x : Vec) : Int :=
  x.a + 2*x.b + accum n (fun i ↦ (i+3 : Int)*x.u i)

def cut (h t : Int) (n : Nat) (x : Vec) : Int :=
  (t+x.a+x.b+accum n x.u)^2 - h*t - x.a^2 - x.b^2 -
    accum n (fun i ↦ (x.u i)^2) - weight n x

def splitAt (x : Vec) (k : Nat) : Vec := ⟨x.a + 1, x.b + 1, down x.u k⟩

theorem split_legal {x : Vec} {k : Nat} (hx : Legal x) (hp : 0 < x.u k) :
    Legal (splitAt x k) := by
  simp only [Legal, splitAt, down] at *
  grind

theorem split_weight (x : Vec) {k n : Nat} (hk : k < n) :
    weight n (splitAt x k) = weight n x - k := by
  have hw := accum_down x.u k (fun i a ↦ (i+3 : Int)*a) n
  simp only [weight, splitAt, hw, if_pos hk]
  grind

theorem split_cut (h t : Int) (x : Vec) {k n : Nat} (hk : k < n) :
    cut h t n (splitAt x k) =
      cut h t n x + 2 * (t + accum n x.u + x.u k - 1) + k := by
  have hu := accum_down x.u k (fun _ a ↦ a) n
  have hs := accum_down x.u k (fun _ a ↦ a^2) n
  rw [cut, cut, split_weight x hk]
  simp only [splitAt, hu, hs, if_pos hk]
  grind

variable {h t q₀ c v : Int} {n k : Nat} {x : Vec}

theorem split_improves (ht : 1 ≤ t) (hx : Legal x) (hp : 0 < x.u k) (hk : k < n) :
    cut h t n x < cut h t n (splitAt x k) := by
  have hn := accum_nonneg x.u hx.2.2 n
  grind [split_cut]

/-- Consequences of the original scalar minimum and correction rule.
No inequality restricting the support of the minimizers is assumed. -/
structure Bounds (h t : Int) (n : Nat) (q₀ c : Int) : Prop where
  positive : 1 ≤ t
  small : c ≤ 2
  minimum : ∀ y, Legal y → 0 ≤ cut h t n y → q₀ ≤ weight n y
  exceptional : c = 2 → ∀ y, Legal y → 0 ≤ cut h t n y → weight n y = q₀ → y.b = 0

theorem split_bound (hb : Bounds h t n q₀ c) (hx : Legal x) (hf : 0 ≤ cut h t n x)
    (hw : weight n x + v = q₀ + c) (hp : 0 < x.u k) (hk : k < n) :
    (k : Int) + v ≤ 1 := by
  have hl := split_legal hx hp
  have hg := Int.le_trans hf (Int.le_of_lt (split_improves hb.positive hx hp hk))
  have hm := hb.minimum _ hl hg
  have he : c = 2 → weight n (splitAt x k) = q₀ → x.b + 1 = 0 :=
    fun hc ↦ hb.exceptional hc _ hl hg
  have hc := hb.small
  grind [split_weight, Legal]

/-- In actual indexing, j = k+3. Every positive part of index at least 3
satisfies j+v ≤ 4. If j>3 then it is a single part 4 with v=0. -/
theorem support (hb : Bounds h t n q₀ c) (hx : Legal x) (hv : 0 ≤ v)
    (hf : v ≤ cut h t n x) (hw : weight n x + v = q₀ + c)
    (hk : k < n) (hp : 0 < x.u k) :
    (k : Int) + 3 + v ≤ 4 ∧ (k ≠ 0 → k = 1 ∧ v = 0 ∧ x.u k = 1) := by
  have h0 := Int.le_trans hv hf
  have h1 := split_bound hb hx h0 hw hp hk
  have hg := Int.le_trans h0 (Int.le_of_lt (split_improves hb.positive hx hp hk))
  have hh : weight n (splitAt x k) + (v + k) = q₀ + c := by grind [split_weight]
  have h2 : 0 < (splitAt x k).u k → (k : Int) + (v + k) ≤ 1 :=
    fun ha ↦ split_bound hb (split_legal hx hp) hg hh ha hk
  simp only [splitAt, down, if_pos] at h2
  omega

/-- The upper tail is encoded as another vector, with a=s_(h+1), b=s_(h+2).
Any positive higher entry would itself contribute at least three. -/
theorem high_tail_zero (hx : Legal x) (hw : weight n x ≤ 2) (hk : k < n) :
    x.u k = 0 := by
  by_cases hp : 0 < x.u k
  · have hn := accum_nonneg (fun i ↦ (i+3 : Int) * (splitAt x k).u i)
      (fun i ↦ Int.mul_nonneg (by omega) ((split_legal hx hp).2.2 i)) n
    have hh := split_weight x hk
    simp only [weight, splitAt] at hn hh hw
    grind [Legal]
  · grind [Legal]

theorem accum_zero (f : Nat → Int) (n : Nat) (hf : ∀ i, i < n → f i = 0) :
    accum n f = 0 := by
  induction n <;> grind [accum]

/-- Sh is the h-class size. X is the total number of upper vertices. -/
def Rows (X Sh v : Int) (y : Vec) : Prop :=
  (v = 0 ∧ Sh = X ∧ y.a = 0 ∧ y.b = 0) ∨
  (v = 1 ∧ Sh = X - 1 ∧ y.a = 1 ∧ y.b = 0) ∨
  (v = 2 ∧ Sh = X - 2 ∧ y.a = 2 ∧ y.b = 0) ∨
  (v = 2 ∧ Sh = X - 1 ∧ y.a = 0 ∧ y.b = 1)

theorem upper_rows {X Sh : Int} (hx : Legal x) (hw : weight n x ≤ 2)
    (hs : X = Sh + x.a + x.b + accum n x.u) :
    Rows X Sh (weight n x) x ∧ ∀ i, i < n → x.u i = 0 := by
  have ht : ∀ i, i < n → x.u i = 0 := fun _ hi ↦ high_tail_zero hx hw hi
  have hz := accum_zero (fun i ↦ (i+3 : Int) * x.u i) n
    (fun i hi ↦ by simp [ht i hi])
  have hu := accum_zero x.u n ht
  grind [Legal, weight, Rows]

theorem weight_nonneg (n : Nat) (hx : Legal x) : 0 ≤ weight n x := by
  have hn := accum_nonneg (fun i ↦ (i+3 : Int) * x.u i)
    (fun i ↦ Int.mul_nonneg (by omega) (hx.2.2 i)) n
  grind [Legal, weight]

/-- Shape conclusion conditional only on the scalar budget data, the cut
inequality, the degree-sum identity and the number of upper vertices. -/
theorem shapes {y : Vec} {Sh : Int} {m : Nat} (hb : Bounds h t n q₀ c)
    (hx : Legal x) (hy : Legal y) (hf : weight m y ≤ cut h t n x)
    (hw : weight n x + weight m y = q₀ + c)
    (hs : t + x.a + x.b + accum n x.u = Sh + y.a + y.b + accum m y.u) :
    (Rows (t + x.a + x.b + accum n x.u) Sh (weight m y) y ∧
      ∀ i, i < m → y.u i = 0) ∧
    (∀ i, i < n → 0 < x.u i → (i : Int) + 3 + weight m y ≤ 4 ∧
      (i ≠ 0 → i = 1 ∧ weight m y = 0 ∧ x.u i = 1)) := by
  have hv := weight_nonneg m hy
  have hq := hb.minimum x hx (Int.le_trans hv hf)
  have hc := hb.small
  exact ⟨upper_rows hy (by omega) hs, fun _ hi hp ↦ support hb hx hv hf hw hi hp⟩

#print axioms shapes
#print axioms support
#print axioms upper_rows
#print axioms split_cut
end Irregular29
