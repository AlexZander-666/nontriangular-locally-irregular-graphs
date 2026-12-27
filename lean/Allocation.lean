import Balance
import Graph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! # From a finite class allocation to a deletion graph on Fin n -/

namespace P29.Balance

open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ}
  (s label : I → ℕ) (inj : Function.Injective label)
  (le : ∀ i, s i ≤ label i) (sum : ∑ i, s i = n)

theorem partition (s : I → ℕ) (sum : ∑ i, s i = n) :
    ∃ c : Fin n → I, ∀ i, (fiber c i).card = s i := by
  let E : (Σ i, Fin (s i)) ≃ Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_fin] using sum)
  let c := fun x ↦ (E.symm x).1
  refine ⟨c, fun i ↦ card_eq_of_bijective (fun j hj ↦ E ⟨i, ⟨j, hj⟩⟩) ?_ ?_ ?_⟩
  · intro x hx
    have h := (in_fiber c i x).mp hx
    subst i
    exact ⟨(E.symm x).2.val, (E.symm x).2.isLt, E.apply_symm_apply x⟩
  · intro j hj
    simp [c]
  · intro j k hj hk h
    have eq := E.injective h
    exact congrArg (fun p : Σ i, Fin (s i) ↦ p.2.val) eq

theorem edge_sum (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (c : Fin n → I) (size : ∀ i, (fiber c i).card = s i)
    (de : ∀ x, H.degree x + 1 = label (c x)) :
    2 * (H.edgeFinset.card : ℤ) = ∑ i, (s i : ℤ) * ((label i : ℤ) - 1) := by
  calc
    _ = ∑ x, (H.degree x : ℤ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges.symm
    _ = _ := by
      rw [← sum_fiberwise univ c]
      refine sum_congr rfl (fun i _ ↦ ?_)
      change (∑ x ∈ fiber c i, (H.degree x : ℤ)) = _
      calc
        _ = ∑ _x ∈ fiber c i, ((label i : ℤ) - 1) := by
          refine sum_congr rfl fun x hx ↦ ?_
          have h := de x
          rw [(in_fiber c i x).mp hx] at h
          omega
        _ = _ := by rw [sum_const, size, nsmul_eq_mul]

include inj le sum in
theorem from_allocation (e : I → I → ℕ)
    (sym : ∀ i j, e i j = e j i) (diag : ∀ i, e i i = 0)
    (row : ∀ i, ∑ j, e i j = s i * (label i - s i))
    (cap : ∀ i j, e i j ≤ s i * s j) :
    ∃ H : SimpleGraph (Fin n), P29.Cluster H ∧
      2 * (H.edgeFinset.card : ℤ) = ∑ i, (s i : ℤ) * ((label i : ℤ) - 1) := by
  obtain ⟨c, size⟩ := partition s sum
  let d := fun i ↦ label i - s i
  have q : Quotas c e d := ⟨sym, diag, fun i j ↦ by rw [size, size]; exact cap i j,
    fun i ↦ by rw [size]; exact row i⟩
  obtain ⟨M, v, _, _, h⟩ := realize_graph c e d q
  have de (x) : (deletion c v).degree x + 1 = label (c x) := by
    rw [h, size]
    exact Nat.add_sub_of_le (le _)
  let H := deletion c v
  have allDec (r : DecidableRel H.Adj) : ∀ x, @SimpleGraph.degree _ H x
      (by letI := r; infer_instance) + 1 = label (c x) := by
    rw [Subsingleton.elim r (decDeletion c v)]
    exact de
  have de' := allDec (fun _ _ ↦ Classical.propDecidable _)
  refine ⟨H, ?_, ?_⟩
  · intro x y xy eq
    have ce : c x = c y := inj ((de' x).symm.trans ((congrArg Nat.succ eq).trans (de' y)))
    exact Or.inr ⟨ce, xy⟩
  · exact @edge_sum I _ _ n s label H (fun _ _ ↦ Classical.propDecidable _) c size de'

include inj le sum in
theorem from_half (m : ℕ)
    (total : ∑ i, s i * (label i - s i) = 2 * m)
    (bound : ∀ i, s i * (label i - s i) ≤ m)
    (cap : ∀ i j, i ≠ j → min (s i * (label i - s i)) (s j * (label j - s j)) ≤
      s i * s j) :
    ∃ H : SimpleGraph (Fin n), P29.Cluster H ∧
      2 * (H.edgeFinset.card : ℤ) = ∑ i, (s i : ℤ) * ((label i : ℤ) - 1) := by
  obtain ⟨c, size⟩ := partition s sum
  obtain ⟨e, q⟩ := quota_allocation c (fun i ↦ label i - s i) m
    (fun i ↦ s i * (label i - s i)) (fun i ↦ by rw [size]) total bound
    (fun i j h ↦ by rw [size, size]; exact cap i j h)
  exact from_allocation s label inj le sum e q.sym q.diag
    (fun i ↦ by simpa only [size] using q.total i)
    (fun i j ↦ by simpa only [size] using q.cap i j)

end
end P29.Balance
