import EightCounts
import Scan
open Irregular29
namespace P29.Profiles.Eight

theorem parameters : Params 8 4 2 := by
  constructor <;> decide +kernel

theorem totals : base 4 2 = 14 ∧ Scalar.minimum 4 2 = 2 ∧ target 4 2 = 9 ∧
    Scalar.slack 4 2 (base 4 2) = 2 := by
  unfold target Scalar.slack
  norm_num only [Nat.cast_ofNat]
  rw [← Scan.first_eq (by decide : (1:ℤ) ≤ 2) (by decide : (2:ℤ) < 4),
      ← Scan.answer_eq (by decide : (1:ℤ) ≤ 2) (by decide : (2:ℤ) < 4)]
  decide +kernel

def scores (s : Fin 8 → ℕ) : Prop :=
  weight 2 (lv (extend s) 2) = 2 ∧ weight 8 (uv (extend s) 4) = 2 ∧
  cut 4 2 2 (lv (extend s) 2) = 2

theorem same_scores : scores first ∧ scores second := by
  unfold scores
  decide +kernel

theorem screened : Good 4 2 first ∧ Good 4 2 second := by
  constructor <;> constructor
  all_goals first | decide +kernel | skip
  all_goals try rw [totals.2.2.1]; decide +kernel
  all_goals
    unfold tests
    dsimp only
    norm_num only [Nat.cast_ofNat]
    rw [totals.2.1,totals.2.2.2]
    refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
    all_goals try unfold Rows
    all_goals decide +kernel

end P29.Profiles.Eight
