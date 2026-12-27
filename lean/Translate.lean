import Extremal
import Scalar

/-! Equivalence of finite prefixes (Shapes) and finitely supported deficits (Extremal). -/
namespace P29.Translate

open Irregular29
open P29.Extremal hiding Vec
abbrev Deficit := P29.Extremal.Vec

/-- Only indices strictly below n are interpreted in the scalar tail. -/
structure Fits (n : ℕ) (x : Irregular29.Vec) (u : Deficit) : Prop where
  legal : Legal x
  zero : (u 0 : ℤ) = x.a
  one : (u 1 : ℤ) = x.b
  tail : ∀ k, k < n → (u (k+2) : ℤ) = x.u k
  outside : ∀ i, n+2 ≤ i → u i = 0

variable {n : ℕ} {x : Irregular29.Vec} {u : Deficit} {h t B : ℤ}

theorem toShapes (u : Deficit) : ∃ n x, Fits n x u := by
  refine ⟨u.support.sup id, ⟨u 0, u 1, fun i ↦ u (i+2)⟩, ?_, rfl, rfl, fun _ _ ↦ rfl, ?_⟩
  · simp [Legal]
  · intro i hi
    by_contra hn
    have hx : i ≤ u.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn)
    omega

theorem ofShapes (n : ℕ) (hx : Legal x) : ∃ u, Fits n x u := by
  let f : ℕ → ℕ
    | 0 => x.a.toNat
    | 1 => x.b.toNat
    | k+2 => if k < n then (x.u k).toNat else 0
  have hz : ∀ i, n+2 ≤ i → f i = 0 := by
    intro i hi
    rcases i with _|_|k
    · omega
    · omega
    · simp [f, show ¬k < n by omega]
  have hs : ∀ i, f i ≠ 0 → i ∈ Finset.range (n+2) := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hg ↦ hi (hz i hg))
  refine ⟨Finsupp.onFinset _ f hs, hx, Int.toNat_of_nonneg hx.1,
    Int.toNat_of_nonneg hx.2.1, ?_, hz⟩
  intro k hk
  simp [f, hk, Int.toNat_of_nonneg (hx.2.2 k)]

theorem range_eq (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = accum n f := by
  induction n <;> simp [accum, Finset.sum_range_succ, *]

theorem total (hh : Fits n x u) (f : ℕ → ℤ → ℤ) (hz : ∀ i, f i 0 = 0) :
    u.sum (fun i a ↦ f i a) =
      f 0 x.a + f 1 x.b + accum n (fun i ↦ f (i+2) (x.u i)) := by
  have hs : u.support ⊆ Finset.range (n+2) := by
    intro k hk
    exact Finset.mem_range.mpr (lt_of_not_ge fun hg ↦
      Finsupp.mem_support_iff.mp hk (hh.outside k hg))
  rw [Finsupp.sum_of_support_subset _ hs _ (fun i _ ↦ hz i), Finset.sum_range_succ',
    Finset.sum_range_succ', hh.zero, hh.one, ← range_eq]
  have he : (∑ i ∈ Finset.range n, f (i+2) (u (i+2))) =
      ∑ i ∈ Finset.range n, f (i+2) (x.u i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hh.tail i (Finset.mem_range.mp hi)]
  rw [he]
  ring

theorem total_U (hh : Fits n x u) : U u = x.a + x.b + accum n x.u :=
  total hh (fun _ a ↦ a) (by simp)

theorem total_Q (hh : Fits n x u) : Q u = weight n x := by
  have he := total hh (fun i a ↦ ((i : ℤ)+1)*a) (by simp)
  have hi : (fun i : ℕ ↦ (((i+2 : ℕ) : ℤ)+1)*x.u i) =
      (fun i : ℕ ↦ ((i : ℤ)+3)*x.u i) := by
    funext i
    push_cast
    ring
  rw [hi] at he
  norm_num [Q, weight] at he ⊢
  exact he

theorem total_S (hh : Fits n x u) :
    S u = x.a^2 + x.b^2 + accum n (fun i ↦ (x.u i)^2) :=
  total hh (fun _ a ↦ a^2) (by simp)

theorem total_F (hh : Fits n x u) : F h t u = cut h t n x := by
  rw [F, total_Q hh, total_U hh, total_S hh, cut]
  ring

theorem min_eq (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    Scalar.minimum h t = Q u := by
  apply le_antisymm
  · obtain ⟨n, x, hx⟩ := toShapes u
    rw [total_Q hx]
    exact Scalar.minimal ⟨hx.legal, (total_F hx).symm ▸ m.feasible⟩
  · obtain ⟨n, x, hx, he⟩ := Scalar.attained_min h t ht hd
    obtain ⟨v, hv⟩ := ofShapes n hx.1
    rw [← he, ← total_Q hv]
    apply m.least
    rw [total_F hv]
    exact hx.2

theorem pure_iff (hh : Fits n x u) {q : ℤ} (hq : 0 ≤ q) :
    u = pureVec q.toNat ↔ x.a = q ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0 := by
  constructor
  · intro he
    subst u
    refine ⟨?_, ?_, ?_⟩
    · rw [← hh.zero, pure_zero, Int.toNat_of_nonneg hq]
    · rw [← hh.one]
      simp [pureVec]
    · intro k hk
      rw [← hh.tail k hk]
      simp [pureVec]
  · rintro ⟨ha,hb,hu⟩
    ext i
    rcases i with _|_|k
    · have he := hh.zero
      rw [pure_zero]
      omega
    · have he := hh.one
      simp [pureVec]
      omega
    · have hz : u (k+2) = 0 := by
        by_cases hk : k < n
        · have he := hh.tail k hk
          rw [hu k hk] at he
          omega
        · exact hh.outside _ (by omega)
      simp [pureVec, hz]

theorem unique_iff (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    UniquePure h t u ↔
      ∀ n x, Scalar.Feasible h t n x → weight n x = Scalar.minimum h t →
        x.a = Scalar.minimum h t ∧ x.b = 0 ∧ ∀ k, k < n → x.u k = 0 := by
  rw [min_eq ht hd m]
  have hq : 0 ≤ Q u := (U_nonneg u).trans (U_le_Q u)
  constructor
  · intro hu n x hx hw
    obtain ⟨v, hv⟩ := ofShapes n hx.1
    apply (pure_iff hv hq).mp
    have hf : 0 ≤ F h t v := by rw [total_F hv]; exact hx.2
    exact (hu.2 v hf ((total_Q hv).trans hw)).trans hu.1
  · intro hall
    have hp : ∀ v, 0 ≤ F h t v → Q v = Q u → v = pureVec (Q u).toNat := by
      intro v hf hw
      obtain ⟨n,x,hx⟩ := toShapes v
      rw [total_F hx] at hf
      rw [total_Q hx] at hw
      exact (pure_iff hx hq).mpr (hall n x ⟨hx.legal,hf⟩ hw)
    have hu := hp u m.feasible rfl
    exact ⟨hu, fun v hf hq ↦ (hp v hf hq).trans hu.symm⟩

theorem exceptional_iff (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    Scalar.Exceptional h t B ↔ (B+Q u)%2 = 0 ∧ UniquePure h t u ∧ 0 < F h t u := by
  unfold Scalar.Exceptional
  rw [← unique_iff ht hd m, min_eq ht hd m]
  have hq : 0 ≤ Q u := (U_nonneg u).trans (U_le_Q u)
  have hf (hu : UniquePure h t u) : F h t u = cut h t 0 (Scalar.pure (Q u)) := by
    conv_lhs => rw [hu.1, F_pure, Int.toNat_of_nonneg hq]
    rw [Scalar.pure_cut]
    ring
  exact ⟨fun ⟨he,hp,hu⟩ ↦ ⟨he,hu,by rw [hf hu]; exact hp⟩,
    fun ⟨he,hu,hp⟩ ↦ ⟨he,by rw [← hf hu]; exact hp,hu⟩⟩

theorem I_eq (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    Scalar.I h t B = (B+Q u+1)/2 + epsilon h t B u := by
  classical
  unfold Scalar.I epsilon
  rw [min_eq ht hd m]
  have hh := exceptional_iff (B := B) ht hd m
  split_ifs <;> tauto

theorem budget_eq (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    Scalar.slack h t B = Extremal.budget h t B u := by
  unfold Scalar.slack
  rw [min_eq ht hd m, I_eq ht hd m, ← target]
  omega

theorem scalar_target (ht : 1 ≤ t) (hd : t < h) (m : Minimum h t u) :
    B + Q u + Extremal.budget h t B u = 2*Scalar.I h t B := by
  rw [I_eq ht hd m, target]

theorem scalar_attainment (ht : 1 ≤ t) (hd : t < h)
    (hb : B%2 = ((h-1)*t)%2) :
    (∃ v, Ready h t (2 * Scalar.I h t B - B) v) ∨
    ∃ w a b f ab af bf, Three h t (Scalar.minimum h t) (Scalar.slack h t B)
      w a b f ab af bf := by
  obtain ⟨u,m,hw⟩ := construction ht (by omega) hb
  have he : 2*Scalar.I h t B - B = Q u + Extremal.budget h t B u := by
    rw [← scalar_target ht hd m]
    omega
  rwa [he, min_eq ht hd m, budget_eq ht hd m]

theorem base_eq (H : ℕ) (t : ℤ) : Extremal.base H t = P29.base H t := by
  simp [Extremal.base, P29.base]

theorem actual_attainment (H : ℕ) (ht : 1 ≤ t) (hd : t < (H : ℤ)) :
    (∃ v, Ready H t (2 * Scalar.I H t (P29.base H t) - P29.base H t) v) ∨
    ∃ w a b f ab af bf, Three H t (Scalar.minimum H t) (Scalar.slack H t (P29.base H t))
      w a b f ab af bf := by
  apply scalar_attainment ht hd
  rw [← base_eq]
  exact base_mod H t

end P29.Translate
