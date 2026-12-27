import Shapes
import Cut

open Irregular29
namespace P29.Scalar
open scoped Classical
noncomputable section

def Feasible (h t : ℤ) (n : ℕ) (x : Vec) := Legal x ∧ 0 ≤ cut h t n x
def attained (h t : ℤ) (r : ℕ) := ∃ n x, Feasible h t n x ∧ weight n x = r
def pure (a : ℤ) : Vec := ⟨a,0,fun _ => 0⟩

theorem pure_cut (h t a : ℤ) :
    cut h t 0 (pure a) = (2*t-1)*a-t*(h-t) := by
  simp [cut,weight,accum,pure]; ring

theorem exists_weight (h t : ℤ) (ht : 1 ≤ t) (hd : t < h) :
    ∃ r, attained h t r := by
  have hc : 0 ≤ cut h t 0 (pure (h-t)) := by
    rw [pure_cut]
    nlinarith
  exact ⟨(h-t).toNat, 0, pure (h-t), ⟨by simp [Legal,pure]; omega, hc⟩,
    by simp [weight,accum,pure]; omega⟩

def minimum (h t : ℤ) : ℤ :=
  if ok : ∃ r, attained h t r then (Nat.find ok : ℤ) else 0

theorem minimal {h t : ℤ} {n : ℕ} {x : Vec} (hf : Feasible h t n x) :
    minimum h t ≤ weight n x := by
  have hn := weight_nonneg n hf.1
  have hp : attained h t (weight n x).toNat := ⟨n,x,hf, by omega⟩
  have hex := Exists.intro _ hp
  rw [minimum, dif_pos hex]
  exact_mod_cast (show (Nat.find hex : ℤ) ≤ weight n x from by
    have := Nat.find_min' hex hp
    omega)

theorem attained_min (h t : ℤ) (ht : 1 ≤ t) (hd : t < h) :
    ∃ n x, Feasible h t n x ∧ weight n x = minimum h t := by
  rw [minimum, dif_pos (exists_weight h t ht hd)]
  exact Nat.find_spec (exists_weight h t ht hd)

def Exceptional (h t B : ℤ) : Prop :=
  (B + minimum h t) % 2 = 0 ∧ 0 < cut h t 0 (pure (minimum h t)) ∧
  ∀ n x, Feasible h t n x → weight n x = minimum h t →
    x.a = minimum h t ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0

def I (h t B : ℤ) : ℤ :=
  (B + minimum h t + 1) / 2 + if Exceptional h t B then 1 else 0

def slack (h t B : ℤ) : ℤ := 2*I h t B - B - minimum h t

theorem two_iff (h t B : ℤ) : slack h t B = 2 ↔ Exceptional h t B := by
  unfold slack I
  split <;> grind [Exceptional]

theorem bounds (h t B : ℤ) (ht : 1 ≤ t) (n : ℕ) :
    Bounds h t n (minimum h t) (slack h t B) where
  positive := ht
  small := by
    unfold slack I
    split
    · rename_i he
      have := he.1
      omega
    · omega
  minimum := fun _ hl hc => minimal ⟨hl,hc⟩
  exceptional := fun he x hl hc hw =>
    (((two_iff h t B).mp he).2.2 n x ⟨hl,hc⟩ hw).2.1

theorem compression {h t B : ℤ} (ht : 1 ≤ t) {x y : Vec} {n m : ℕ} {s : ℤ}
    (hl : Legal x) (hu : Legal y) (hf : weight m y ≤ cut h t n x)
    (hw : 2 * I h t B = B + weight n x + weight m y)
    (hs : t + x.a + x.b + accum n x.u = s + y.a + y.b + accum m y.u) :
    (Rows (t + x.a + x.b + accum n x.u) s (weight m y) y ∧
      ∀ i, i < m → y.u i = 0) ∧
    (∀ i, i < n → 0 < x.u i → (i : ℤ) + 3 + weight m y ≤ 4 ∧
      (i ≠ 0 → i = 1 ∧ weight m y = 0 ∧ x.u i = 1)) ∧
    (weight m y = 2 → x.a = minimum h t ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0) := by
  have hb := bounds h t B ht n
  have hw' : weight n x + weight m y = minimum h t + slack h t B := by
    unfold slack; omega
  have hh := shapes hb hl hu hf hw' hs
  refine ⟨hh.1, hh.2, fun htwo => ?_⟩
  have hm := hb.minimum x hl (by omega)
  have := hb.small
  exact ((two_iff h t B).mp (by omega)).2.2 n x ⟨hl,by omega⟩ (by omega)
end
end P29.Scalar
