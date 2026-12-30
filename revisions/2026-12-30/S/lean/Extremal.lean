import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A.2 and A.3. Coordinate k stands for the manuscript's j = k+1. -/

namespace P29.Extremal

abbrev Vec := ℕ →₀ ℕ
def U (u : Vec) : ℤ := u.sum fun _ n ↦ (n : ℤ)
def Q (u : Vec) : ℤ := u.sum fun k n ↦ ((k : ℤ) + 1) * n
def S (u : Vec) : ℤ := u.sum fun _ n ↦ (n : ℤ) ^ 2
def F (h t : ℤ) (u : Vec) : ℤ := (t + U u)^2 - h*t - S u - Q u
def L (h : ℤ) (k : ℕ) (n : ℕ) : ℤ := n * (h - ((k : ℤ) + 1) - n)
noncomputable def R (h : ℤ) (u : Vec) : ℤ := (u.erase 0).sum (L h)
noncomputable def pureVec (a : ℕ) : Vec := Finsupp.single 0 a

structure Minimum (h t : ℤ) (u : Vec) : Prop where
  feasible : 0 ≤ F h t u
  least : ∀ v, 0 ≤ F h t v → Q u ≤ Q v
  smallest : ∀ v, 0 ≤ F h t v → Q u = Q v → U u ≤ U v

def UniquePure (h t : ℤ) (u : Vec) : Prop :=
  u = pureVec (Q u).toNat ∧ ∀ v, 0 ≤ F h t v → Q v = Q u → v = u

noncomputable def budget (h t B : ℤ) (u : Vec) : ℤ := by
  classical
  exact if (B + Q u) % 2 = 1 then 1
    else if UniquePure h t u ∧ 0 < F h t u then 2 else 0

structure Ready (h t q : ℤ) (v : Vec) : Prop where
  weight : Q v = q
  total : U v ≤ h - t
  size : Q v ≤ h - 1
  first : ∀ k, v k ≤ v 0
  even : F h t v % 2 = 0
  lower : 0 ≤ F h t v
  upper : F h t v ≤ 2 * R h v

variable {h t B : ℤ} {u : Vec}

theorem change_sum (f : ℕ → ℕ → ℤ) (hf : ∀ k, f k 0 = 0) (u : Vec) (k a : ℕ) :
    (u.update k a).sum f = u.sum f - f k (u k) + f k a := by
  have he : (u.update k a).erase k = u.erase k := by
    ext i
    simp [Finsupp.erase_apply]
  have h1 := Finsupp.add_sum_erase' (u.update k a) k f hf
  rw [he, Finsupp.update_apply, if_pos rfl] at h1
  have h2 := Finsupp.add_sum_erase' u k f hf
  omega

theorem U_up (u : Vec) (k a : ℕ) : U (u.update k a) = U u - u k + a :=
  change_sum _ (by simp) _ _ _
theorem Q_up (u : Vec) (k a : ℕ) :
    Q (u.update k a) = Q u - ((k : ℤ) + 1)*u k + ((k : ℤ) + 1)*a :=
  change_sum _ (by simp) _ _ _
theorem S_up (u : Vec) (k a : ℕ) :
    S (u.update k a) = S u - (u k : ℤ)^2 + (a : ℤ)^2 :=
  change_sum _ (by simp) _ _ _

@[simp] theorem U_pure (a : ℕ) : U (pureVec a) = a := by simp [U, pureVec]
@[simp] theorem Q_pure (a : ℕ) : Q (pureVec a) = a := by simp [Q, pureVec]
@[simp] theorem S_pure (a : ℕ) : S (pureVec a) = (a : ℤ)^2 := by simp [S, pureVec]
@[simp] theorem pure_zero (a : ℕ) : pureVec a 0 = a := by simp [pureVec]
theorem F_pure (a : ℕ) : F h t (pureVec a) = t * (2*a - (h-t)) - a := by
  simp [F]
  ring

theorem R_identity (h t : ℤ) (u : Vec) :
    R h u = F h t u + (t + U u)*(h-t-U u) - L h 0 (u 0) := by
  have he := Finsupp.add_sum_erase' u 0 (L h) (by simp [L])
  have hs : u.sum (L h) = h * U u - Q u - S u := by
    unfold U Q S Finsupp.sum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold L
    ring
  unfold R F
  rw [hs] at he
  linarith

theorem U_nonneg (u : Vec) : 0 ≤ U u := by
  exact Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _

theorem gap (u : Vec) : Q u - U u = u.sum fun k n ↦ (k : ℤ)*n := by
  unfold Q U Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gap_at (u : Vec) (k : ℕ) : (k : ℤ)*u k ≤ Q u - U u := by
  rw [gap, ← Finsupp.add_sum_erase' u k _ (by simp)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem U_le_Q (u : Vec) : U u ≤ Q u := by
  have hs := gap_at u 0
  simp at hs
  omega

theorem Q_at (u : Vec) (k : ℕ) : ((k : ℤ)+1)*u k ≤ Q u := by
  unfold Q
  rw [← Finsupp.add_sum_erase' u k _ (by simp)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by omega) (Int.natCast_nonneg _))

theorem U_at (u : Vec) (k : ℕ) : (u k : ℤ) ≤ U u := by
  unfold U
  rw [← Finsupp.add_sum_erase' u k _ (by simp)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)

theorem anti (m : Minimum h t u) {i j : ℕ} (hij : i < j) : u j ≤ u i := by
  by_contra! hj
  let v := (u.update i (u j)).update j (u i)
  have hu : U v = U u := by
    simp only [v, U_up, Finsupp.update_apply, if_neg hij.ne']
    ring
  have hs : S v = S u := by
    simp only [v, S_up, Finsupp.update_apply, if_neg hij.ne']
    ring
  have hq : Q v < Q u := by
    simp only [v, Q_up, Finsupp.update_apply, if_neg hij.ne']
    nlinarith [mul_pos (show (0 : ℤ) < (j : ℤ)-i by omega)
      (show (0 : ℤ) < (u j : ℤ)-u i by omega)]
  have hf : 0 ≤ F h t v := by
    have := m.feasible
    unfold F at *
    rw [hu, hs]
    omega
  exact (not_le.mpr hq) (m.least v hf)


theorem Q_pure_of_eq (hu : U u = Q u) : u = pureVec (Q u).toNat := by
  have aux : ∀ i : ℕ, i ≠ 0 → u i = 0 := by
    intro i hi
    have hg := gap_at u i
    by_contra hn
    have hp := mul_pos (show (0 : ℤ) < i by omega) (show (0 : ℤ) < u i by omega)
    omega
  have he : u = pureVec (u 0) := by
    ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [pureVec, Ne.symm hi, aux i hi]
  conv_rhs => rw [he, Q_pure, Int.toNat_natCast]
  exact he

theorem unique_of_eq (m : Minimum h t u) (hu : U u = Q u) : UniquePure h t u := by
  refine ⟨Q_pure_of_eq hu, fun v hv hq ↦ ?_⟩
  have hs := m.smallest v hv hq.symm
  have hl := U_le_Q v
  have he := Q_pure_of_eq (u := v) (by omega)
  rw [hq] at he
  exact he.trans (Q_pure_of_eq hu).symm

theorem feasible_D (ht : 1 ≤ t) (hd : 1 ≤ h-t) :
    0 ≤ F h t (pureVec (h-t).toNat) := by
  rw [F_pure, Int.toNat_of_nonneg (by omega)]
  nlinarith

theorem Q_le_D (m : Minimum h t u) (ht : 1 ≤ t) (hd : 1 ≤ h-t) : Q u ≤ h-t := by
  have he := m.least _ (feasible_D ht hd)
  rwa [Q_pure, Int.toNat_of_nonneg (by omega)] at he

theorem min_exists (ht : 1 ≤ t) (hd : 1 ≤ h-t) : ∃ u, Minimum h t u := by
  classical
  have hx : ∃ q : ℕ, ∃ u, 0 ≤ F h t u ∧ Q u = q :=
    ⟨(h-t).toNat, _, feasible_D ht hd, Q_pure _⟩
  have hy : ∃ n : ℕ, ∃ u, 0 ≤ F h t u ∧ Q u = Nat.find hx ∧ U u = n := by
    obtain ⟨u,hf,hq⟩ := Nat.find_spec hx
    exact ⟨(U u).toNat, u, hf, hq, (Int.toNat_of_nonneg (U_nonneg u)).symm⟩
  obtain ⟨u,hf,hq,hu⟩ := Nat.find_spec hy
  refine ⟨u, hf, fun v hv ↦ ?_, fun v hv he ↦ ?_⟩
  · have hp := (U_nonneg v).trans (U_le_Q v)
    have hl := Nat.find_min' hx (m := (Q v).toNat) ⟨v, hv, (Int.toNat_of_nonneg hp).symm⟩
    omega
  · have hl := Nat.find_min' hy (m := (U v).toNat)
      ⟨v, hv, he.symm.trans hq, (Int.toNat_of_nonneg (U_nonneg v)).symm⟩
    have := U_nonneg v
    omega

theorem sq_mod (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide

theorem S_mod (u : Vec) : S u % 2 = U u % 2 := by
  unfold S U Finsupp.sum
  generalize u.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Int.add_emod, sq_mod, ih, ← Int.add_emod]

theorem F_mod (u : Vec) (hb : B % 2 = ((h-1)*t) % 2) :
    F h t u % 2 = (B+Q u) % 2 := by
  have hs := S_mod u
  have hx := sq_mod (t+U u)
  rw [sub_mul, one_mul] at hb
  unfold F
  omega

theorem R_at (hq : Q u ≤ h-1) :
    (u 1 : ℤ) * (h-2-u 1) ≤ R h u := by
  unfold R
  rw [← Finsupp.add_sum_erase' (u.erase 0) 1 (L h) (by simp [L])]
  have he : L h 1 ((u.erase 0) 1) = (u 1 : ℤ) * (h-2-u 1) := by simp [L]
  rw [he]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro k hk
  have hp : ((u.erase 0).erase 1) k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have heq : ((u.erase 0).erase 1) k = u k := by
    simp only [Finsupp.erase_apply] at *
    split_ifs at * <;> simp_all
  rw [heq] at hp ⊢
  apply mul_nonneg (Int.natCast_nonneg _)
  have h1 := Q_at u k
  nlinarith [mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ (u k : ℤ) - 1 by omega)]

theorem first_max (m : Minimum h t u) (k : ℕ) : u k ≤ u 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · exact anti m (by omega)

theorem first_pos (m : Minimum h t u) (ht : 1 ≤ t) (hd : 1 ≤ h-t) : 0 < u 0 := by
  by_contra! hn
  have he : u = pureVec 0 := by
    ext k
    have ht := first_max m k
    simp [pureVec]
    omega
  have hf := m.feasible
  rw [he, F_pure] at hf
  simp at hf
  nlinarith

theorem F_upper (m : Minimum h t u) (hp : 0 < u 0) :
    F h t u ≤ 2 * (t+U u-u 0) - 2 := by
  let v := u.update 0 (u 0 - 1)
  have hu : U v = U u - 1 := by rw [U_up]; omega
  have hq : Q v = Q u - 1 := by simp [v, Q_up]; omega
  have hs : S v = S u - 2*u 0 + 1 := by
    rw [S_up, Nat.cast_sub hp, Nat.cast_one]
    ring
  have hf : ¬0 ≤ F h t v := fun hl ↦ by have := m.least v hl; omega
  unfold F at hf ⊢
  rw [hu, hs, hq] at hf
  linarith


theorem pure_if_tail (m : Minimum h t u) (hz : u 1 = 0) : u = pureVec (u 0) := by
  ext k
  rcases k with _|_|k
  · simp
  · simp [pureVec, hz]
  · have hl := anti m (show 1 < k+1+1 by omega)
    simp [pureVec]
    omega

theorem Q_at_least_two (m : Minimum h t u) (ht : 1 ≤ t) (hd : 3 ≤ h-t) : 2 ≤ Q u := by
  have hp := first_pos m ht (by omega)
  have hs := U_at u 0
  have hg := gap_at u 1
  have hu := U_le_Q u
  by_contra! hn
  have he := pure_if_tail m (by omega)
  have hf := m.feasible
  rw [he, F_pure, show u 0 = 1 by omega] at hf
  norm_num at hf
  nlinarith

theorem Q_strict (m : Minimum h t u) (ht : 2 ≤ t) (hd : 3 ≤ h-t) : Q u ≤ h-t-1 := by
  have hx : (↑(h-t-1).toNat : ℤ) = h-t-1 := Int.toNat_of_nonneg (by omega)
  have hf : 0 ≤ F h t (pureVec (h-t-1).toNat) := by
    rw [F_pure, hx]
    nlinarith
  have := m.least _ hf
  rwa [Q_pure, hx] at this

theorem multi (m : Minimum h t u) (ht : 1 ≤ t) (hd : 3 ≤ h-t)
    (hb : B % 2 = ((h-1)*t) % 2) (hp : 0 < u 1) :
    ∃ v, Ready h t (Q u + budget h t B u) v := by
  have ha := first_pos m ht (by omega)
  have hq := Q_le_D m ht (by omega)
  have hu := U_le_Q u
  have hr := R_at (u := u) (h := h) (by omega)
  have hg := gap_at u 1
  have he := U_at u 0
  have hr' : h-2-u 1 ≤ R h u := by
    nlinarith [mul_nonneg (show 0 ≤ (u 1 : ℤ)-1 by omega) (show 0 ≤ h-2-u 1 by omega)]
  have hf := m.feasible
  have hfm := F_mod u hb
  have hf' := F_upper m ha
  have hn : ¬ UniquePure h t u := by
    intro hi
    have := congrArg (fun a : Vec ↦ a 1) hi.1
    simp [pureVec] at this
    omega
  have hc : budget h t B u = F h t u % 2 := by
    unfold budget
    simp only [hn, false_and, if_false]
    split <;> omega
  rcases Int.emod_two_eq_zero_or_one (F h t u) with heven|hodd
  · refine ⟨u, by exact ⟨by omega, by omega, by omega, first_max m, heven, hf, by omega⟩⟩
  have hl : Q u ≤ h-t-1 := by
    by_cases h2 : 2 ≤ t
    · exact Q_strict m h2 hd
    · have ht' : t = 1 := by omega
      rw [ht', mul_one] at hb
      omega
  have hns : u.support.Nonempty := ⟨1, Finsupp.mem_support_iff.mpr hp.ne'⟩
  let k := u.support.max' hns
  have hk : 1 ≤ k := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hp.ne')
  have hk' : 0 < u k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (Finset.max'_mem _ hns))
  have hz : u (k+1) = 0 := by
    by_contra h
    have hl : k+1 ≤ k := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
    omega
  let v := (u.update k (u k - 1)).update (k+1) 1
  have hx : ((u k - 1 : ℕ) : ℤ) = u k - 1 := by omega
  have hv0 : v 0 = u 0 := by simp [v, Finsupp.update_apply, show 0 ≠ k by omega]
  have hv : ∀ i, v i ≤ v 0 := by
    intro i
    rw [hv0]
    have := first_max m i
    unfold v
    simp only [Finsupp.update_apply]
    split_ifs <;> subst_vars <;> omega
  have hvu : U v = U u := by simp [v, U_up, hz, hx]
  have hvq : Q v = Q u+1 := by simp [v, Q_up, hz, hx]; ring
  have hvs : S v = S u - 2*u k + 2 := by simp [v, S_up, hz, hx]; ring
  have hvf : F h t v = F h t u + 2*u k - 3 := by
    unfold F
    rw [hvu, hvs, hvq]
    ring
  have hvr : R h v = R h u + 2*u k - 3 := by
    rw [R_identity h t v, R_identity h t u, hvu, hv0, hvf]
    ring
  exact ⟨v, by exact ⟨by omega, by omega, by omega, hv, by omega, by omega, by omega⟩⟩

theorem mono (m : Minimum h t u) (ht : 1 ≤ t) (hd : 3 ≤ h-t)
    (hb : B % 2 = ((h-1)*t) % 2) (hz : u 1 = 0) :
    ∃ v, Ready h t (Q u + budget h t B u) v := by
  have he := pure_if_tail m hz
  have hqu : Q u = u 0 := by conv_lhs => rw [he, Q_pure]
  have huu : U u = u 0 := by conv_lhs => rw [he, U_pure]
  have huniq := unique_of_eq m (by omega)
  have ha := first_pos m ht (by omega)
  have hq := Q_le_D m ht (by omega)
  have h2 := Q_at_least_two m ht hd
  have hf := m.feasible
  have hfm := F_mod u hb
  have hf' := F_upper m ha
  have hc : budget h t B u =
      if F h t u % 2 = 1 then 1 else if 0 < F h t u then 2 else 0 := by
    unfold budget
    simp [huniq, hfm]
  by_cases hf0 : F h t u = 0
  · have hr := R_at (u := u) (h := h) (by omega)
    rw [hz] at hr
    simp [hf0] at hc
    exact ⟨u, by exact ⟨by omega, by omega, by omega, first_max m, by omega, hf, by omega⟩⟩
  have hqs := Q_strict m (by omega) hd
  let k : ℕ := if F h t u % 2 = 1 then 1 else 2
  have hk : 1 ≤ k ∧ k ≤ 2 ∧ budget h t B u = k ∧ (F h t u - k) % 2 = 0 := by
    unfold k
    split_ifs at * <;> omega
  let v := (pureVec (u 0 - 1)).update k 1
  have hkn : 0 ≠ k := by omega
  have hzero : pureVec (u 0 - 1) k = 0 := by simp [pureVec, hkn]
  have hv0 : (v 0 : ℤ) = u 0 - 1 := by simp [v, Finsupp.update_apply, hkn]; omega
  have hv : ∀ i, v i ≤ v 0 := by
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · have hvi : v i ≤ 1 := by
        simp [v, Finsupp.update_apply, pureVec, Ne.symm hi]
        split <;> omega
      omega
  have hvu : U v = U u := by rw [U_up, hzero, U_pure]; omega
  have hvq : Q v = Q u + k := by rw [Q_up, hzero, Q_pure]; simp; omega
  have hvs : S v = S u - 2*u 0 + 2 := by
    have hsu : S u = (u 0 : ℤ)^2 := by conv_lhs => rw [he, S_pure]
    rw [S_up, hzero, S_pure, hsu, Nat.cast_sub ha]
    simp
    ring
  have hvf : F h t v = F h t u + 2*u 0 - k - 2 := by
    unfold F
    rw [hvu, hvs, hvq]
    ring
  have hvr : R h v = h-k-2 := by
    rw [R_identity h t v, hvu, huu, hvf]
    have hfq : F h t u = t * (2*u 0 - (h-t)) - u 0 := by conv_lhs => rw [he, F_pure]
    rw [hfq]
    unfold L
    rw [hv0]
    push_cast
    ring
  exact ⟨v, by exact ⟨by omega, by omega, by omega, hv, by omega, by omega, by omega⟩⟩

theorem large (m : Minimum h t u) (ht : 1 ≤ t) (hd : 3 ≤ h-t)
    (hb : B % 2 = ((h-1)*t) % 2) : ∃ v, Ready h t (Q u + budget h t B u) v := by
  by_cases hz : u 1 = 0
  · exact mono m ht hd hb hz
  · exact multi m ht hd hb (by omega)


/-- For D=1 or 2 the only minimizing vector is D e₁. -/
theorem small_min (m : Minimum h t u) (ht : 1 ≤ t) (hd : 1 ≤ h-t) (hd' : h-t ≤ 2) :
    Q u = h-t ∧ UniquePure h t u ∧ F h t u = (t-1)*(h-t) := by
  have hp := first_pos m ht hd
  have hq := Q_le_D m ht hd
  have hg := gap_at u 1
  have hu : (u 0 : ℤ) + u 1 ≤ U u := by
    have h1 := U_at (u.erase 0) 1
    simp at h1
    unfold U
    rw [← Finsupp.add_sum_erase' u 0 _ (by simp)]
    exact add_le_add le_rfl h1
  have he := pure_if_tail m (by omega)
  have hqu : Q u = u 0 := by conv_lhs => rw [he, Q_pure]
  have huu : U u = u 0 := by conv_lhs => rw [he, U_pure]
  have hfq : F h t u = t * (2*u 0 - (h-t)) - u 0 := by conv_lhs => rw [he, F_pure]
  have ha : (u 0 : ℤ) = h-t := by
    by_contra hn
    have hf := m.feasible
    rw [hfq, show (u 0 : ℤ) = 1 by omega, show h-t = 2 by omega] at hf
    norm_num at hf
  exact ⟨by omega, unique_of_eq m (by omega), by rw [hfq, ha]; ring⟩

theorem small_one (m : Minimum h t u) (ht : t = 1) (hd : 1 ≤ h-t) (hd' : h-t ≤ 2)
    (hb : B % 2 = ((h-1)*t) % 2) : Ready h t (Q u + budget h t B u) u := by
  obtain ⟨hq,_,hf⟩ := small_min m (by omega) hd hd'
  rw [show t-1 = 0 by omega, zero_mul] at hf
  have hp := F_mod u hb
  have hc : budget h t B u = 0 := by
    unfold budget
    rw [← hp, hf]
    simp
  have h1 : u 1 = 0 := by
    have hel := (small_min m (by omega) hd hd').2.1.1
    have hx := congrArg (fun v : Vec ↦ v 1) hel
    simpa [pureVec] using hx
  have hr := R_at (u := u) (h := h) (by omega)
  simp [h1] at hr
  have hu := U_le_Q u
  exact ⟨by omega, by omega, by omega, first_max m, by omega, by omega, by omega⟩

/-- In A.3, sizes a,b,f belong to h−1,h,h+w. Cross-class counts are ab,af,bf.
Only classes below h−1 are already filled. -/
structure Three (h t q c w a b f ab af bf : ℤ) : Prop where
  label : 1 ≤ w
  sizes : 1 ≤ a ∧ a ≤ h-1 ∧ 1 ≤ b ∧ b ≤ h ∧ 1 ≤ f ∧ f ≤ h+w
  total : a + b + f = h-1+t
  low : h-1-a = q
  high : w*f = c
  left : ab + af = a*(h-1-a)
  middle : ab + bf = b*(h-b)
  right : af + bf = f*(h+w-f)
  capAB : 0 ≤ ab ∧ ab ≤ a*b
  capAF : 0 ≤ af ∧ af ≤ a*f
  capBF : 0 ≤ bf ∧ bf ≤ b*f

theorem case_one (m : Minimum h t u) (ht : 2 ≤ t) (hd : h-t = 1)
    (hb : B % 2 = ((h-1)*t) % 2) :
    let w : ℤ := if h % 2 = 1 then 1 else 2
    let z := (h+w) / 2
    Three h t (Q u) (budget h t B u) w (h-2) (h-1) 1 (h-1-z) (z-1) z := by
  obtain ⟨hq, hp, hf⟩ := small_min m (by omega) (by omega) (by omega)
  have hm := F_mod u hb
  have hpos : 0 < F h t u := by rw [hf, hd]; omega
  let w : ℤ := if h % 2 = 1 then 1 else 2
  let z := (h+w)/2
  have hc : budget h t B u = w := by
    unfold budget w
    rw [← hm, if_pos (And.intro hp hpos), hf, hd, mul_one]
    split_ifs <;> omega
  have hz : 1 ≤ z ∧ z ≤ h-1 ∧ 2*z = h+w ∧ 1 ≤ w := by
    unfold z w
    split_ifs <;> omega
  change Three h t (Q u) (budget h t B u) w (h-2) (h-1) 1 (h-1-z) (z-1) z
  refine ⟨hz.2.2.2, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · omega
  · exact ⟨by omega, by nlinarith⟩
  · omega
  · omega

theorem case_two (m : Minimum h t u) (ht : 2 ≤ t) (hd : h-t = 2)
    (hb : B % 2 = ((h-1)*t) % 2) :
    Three h t (Q u) (budget h t B u) 1 (h-3) (h-2) 2 (h-4) (h-2) h := by
  obtain ⟨hq, hp, hf⟩ := small_min m (by omega) (by omega) (by omega)
  have hm := F_mod u hb
  have hpos : 0 < F h t u := by rw [hf, hd]; omega
  have hc : budget h t B u = 2 := by
    unfold budget
    rw [← hm, if_pos (And.intro hp hpos), hf, hd]
    split_ifs <;> omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · exact ⟨by omega, by nlinarith⟩
  · omega
  · omega

/-- The correction is exactly 2I−B−q₀, including the unique-pure exception. -/
noncomputable def epsilon (h t B : ℤ) (u : Vec) : ℤ := by
  classical
  exact if (B+Q u)%2 = 0 ∧ UniquePure h t u ∧ 0 < F h t u then 1 else 0

theorem target (h t B : ℤ) (u : Vec) :
    B + Q u + budget h t B u = 2 * ((B + Q u + 1) / 2 + epsilon h t B u) := by
  unfold epsilon budget
  by_cases hx : UniquePure h t u ∧ 0 < F h t u <;>
    rcases Int.emod_two_eq_zero_or_one (B + Q u) with he|he <;>
    simp only [he, hx, and_false, and_true] <;> split_ifs <;> first | contradiction | omega

theorem construction (ht : 1 ≤ t) (hd : 1 ≤ h-t) (hb : B % 2 = ((h-1)*t) % 2) :
    ∃ u, Minimum h t u ∧
      ((∃ v, Ready h t (Q u + budget h t B u) v) ∨
      ∃ w a b f ab af bf, Three h t (Q u) (budget h t B u) w a b f ab af bf) := by
  obtain ⟨u, m⟩ := min_exists ht hd
  refine ⟨u, m, ?_⟩
  by_cases hg : 3 ≤ h-t
  · exact Or.inl (large m ht hg hb)
  by_cases hs : t = 1
  · exact Or.inl ⟨u, small_one m hs hd (by omega) hb⟩
  right
  by_cases he : h-t = 1
  · exact ⟨_, _, _, _, _, _, _, case_one m (by omega) he hb⟩
  · exact ⟨_, _, _, _, _, _, _, case_two m (by omega) (by omega) hb⟩


/-- The zero index contributes zero, so this is the sum over 1 ≤ i < h. -/
def base (h t : ℤ) : ℤ :=
  (∑ i ∈ Finset.range h.toNat, (i : ℤ) * (i-1 : ℤ)) + (h-1)*t

theorem base_mod (h t : ℤ) : base h t % 2 = ((h-1)*t) % 2 := by
  have he : ∀ n : ℕ, (∑ i ∈ Finset.range n, (i : ℤ) * (i-1 : ℤ)) % 2 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsq := sq_mod (n : ℤ)
      rw [Finset.sum_range_succ, mul_sub, mul_one, ← pow_two]
      omega
  unfold base
  rw [Int.add_emod, he, zero_add, Int.emod_emod]

/-- Unconditional arithmetic part of A.2 and A.3, for every positive t < h.
The graph realization step is separate. -/
theorem attainment (ht : 1 ≤ t) (hd : 1 ≤ h-t) :
    ∃ u, Minimum h t u ∧
      let b := base h t
      let i := (b + Q u + 1) / 2 + epsilon h t b u
      ((∃ v, Ready h t (2*i-b) v) ∨
      ∃ w a b' f ab af bf, Three h t (Q u) (2*i-b-Q u) w a b' f ab af bf) := by
  obtain ⟨u, m, hw⟩ := construction ht hd (base_mod h t)
  refine ⟨u, m, ?_⟩
  dsimp only
  rw [← target h t (base h t) u]
  have hq : base h t + Q u + budget h t (base h t) u - base h t =
      Q u + budget h t (base h t) u := by omega
  rw [hq, add_sub_cancel_left]
  exact hw

end P29.Extremal
