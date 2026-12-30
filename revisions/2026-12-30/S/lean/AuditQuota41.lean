import Quota41

open P29 P29.Balance P29.Extremal P29.Build
open Finset

#check @half_of_rows
#print axioms half_of_rows
#check @quotas_iff_half
#print axioms quotas_iff_half
#check @amount_of_size
#print axioms amount_of_size
#check @half_iff_bal
#print axioms half_iff_bal
#check @quotas_iff_bal
#print axioms quotas_iff_bal

-- The empty index type has a zero half-sum witness.
example : ∃ m : ℕ, (∑ _ : Fin 0, (0 : ℕ)) = 2*m ∧ ∀ _ : Fin 0, 0 ≤ m :=
  half_of_rows (e := fun _ _ => 0) (fun _ _ => rfl) (fun _ => rfl) (fun _ => by simp)

-- One loop, or just one oriented off-diagonal entry, defeats parity.
example : (∑ _ : Fin 1, ∑ _ : Fin 1, (1 : ℕ)) % 2 = 1 := by simp
example : (∑ i : Fin 2, ∑ j : Fin 2, if i < j then (1 : ℕ) else 0) % 2 = 1 := by
  simp only [Fin.sum_univ_two]
  decide

-- Even totals alone do not control the largest row.
example : (∑ _ : Fin 1, (2 : ℕ)) = 2*1 ∧ ¬ ((2 : ℕ) ≤ 1) := by simp

-- h = 3, t = 1, n = 4, labels 2,1,0,3 have sizes 0,1,0,3.
-- The degree-zero class survives, but all four external demands vanish.
example : ∃ c : Fin 4 → Fin 4,
    (∀ i, ((fiber c i).card : ℤ) = count 3 1 (pureVec 2) i) ∧
    ∃ e, Quotas c e (fun i => label 3 i - (fiber c i).card) :=
  (quotas_iff_bal (h := 3) (t := 1) (u := pureVec 2) (n := 4)
    (by decide) (by simp) (by simp) (fun i => by simp [pureVec, Finsupp.single_apply]; split <;> decide)).mpr
    (by simp [R, pureVec, F, U, Q, S, Finsupp.sum])

-- Isolate each scalar obstruction. The other two conditions hold in each test.
example : F 3 1 (pureVec 0) = -2 ∧ R 3 (pureVec 0) = 0 := by
  simp [R, pureVec, F, U, Q, S, Finsupp.sum]
example : F 4 2 (pureVec 2) = 2 ∧ R 4 (pureVec 2) = 0 := by
  simp [R, pureVec, F, U, Q, S, Finsupp.sum]
example : let v := (pureVec 1).update 1 1
          F 5 2 v = 1 ∧ R 5 v = 2 := by
  simp [R_identity 5 2, F, U_up, Q_up, S_up, L, Finsupp.update_apply,
    show pureVec 1 1 = 0 by simp [pureVec]]

-- Directly check the zero witness on the four slots, without assuming a positive class.
example : (∑ i : Fin 4, b 3 1 (pureVec 2) i) = 2 * (0 : ℤ) ∧
    ∀ i : Fin 4, b 3 1 (pureVec 2) i = 0 :=
  have z (i : Fin 4) : b 3 1 (pureVec 2) i = 0 := by
    simp only [b, count, label, lo, X, U_pure]
    simp only [pureVec, Finsupp.single_apply]
    split_ifs <;> simp_all
    omega
  ⟨by simp [z], z⟩
