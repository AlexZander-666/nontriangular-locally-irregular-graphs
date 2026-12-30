import Supplement
import Recover

/-! Sections 3–5. The same active rows give labelled recovery, ordinary
isomorphism classes and the cycle-type sum. -/
open P29.Orbits SimpleGraph MulAction
open scoped Classical
noncomputable section

namespace P29.Orbits

variable {J : Type*} [LinearOrder J] [Fintype J] (s needs : J → ℕ)

/-- Exact integer numerator before the unique group-order division. -/
theorem exact_numerator :
    (∑ p : Shapes s, (∏ i, multiplicity (p i)) * coefficient needs p) =
      Nat.card (Quotient (orbitRel (Gamma s) (Row s needs))) *
        ∏ i, (s i).factorial :=
  Eq.trans (Finset.sum_congr rfl fun p _ =>
    congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => (weight_formula (p i)).symm)
      (fixed_eq_coeff needs (profile_rep s p)).symm)
    (weighted_sum s (Row s needs))

theorem impossible_type (empty : IsEmpty (Row s needs)) (p : Shapes s) :
    coefficient needs p = 0 :=
  (fixed_eq_coeff needs (profile_rep s p)).symm.trans
    (Nat.card_eq_zero.mpr (Or.inl ⟨fun x => empty.false x.val⟩))

end P29.Orbits

namespace P29.Profiles
variable {n h t : ℕ}

abbrev ActiveRow (s : Fin n → ℕ) := Row (aSize s (need s)) (aNeed s (need s))
abbrev ActiveClass (s : Fin n → ℕ) :=
  Quotient (orbitRel (Gamma (aSize s (need s))) (ActiveRow s))

def activeNumber (s : Fin n → ℕ) : ActiveRow s ≃ Fin (L s) :=
  (Equiv.ofBijective _ (includeRow_bijective s (need s))).trans (numbering s)

abbrev Codes (n h t : ℕ) :=
  Σ s : Profile n h t, Assignment s.val × Fin (L s.val)

def fromCodes (p : Params n h t) : Codes n h t ≃ Opt n :=
  (Equiv.sigmaCongrRight fun s : Profile n h t =>
    Equiv.prodCongr (Equiv.refl (Assignment s.val)) (numbering s.val).symm).trans
      (labelledEquiv p)

def ordinaryClasses (p : Params n h t) :
    Types n ≃ (Σ s : Profile n h t, ActiveClass s.val) :=
  (quotient_equiv p).symm.trans
    (Equiv.sigmaCongrRight fun s => (activeOrbits s.val (need s.val)).symm)


/-- The indices refer to the very rows used in the action, with no change
of label order between decoding and testing. -/
theorem included_index (s : Fin n → ℕ) (i : Fin (L s)) :
    includeRow s (need s) ((activeNumber s).symm i) = (numbering s).symm i :=
  (Equiv.ofBijective _ (includeRow_bijective s (need s))).apply_symm_apply _

theorem same_index_orbit (p : Params n h t) (s : Profile n h t)
    (i j : Fin (L s.val)) :
    Nonempty ((build p s i).val ≃g (build p s j).val) ↔
      ∃ σ : Gamma (aSize s.val (need s.val)),
        σ • (activeNumber s.val).symm j = (activeNumber s.val).symm i :=
  (equiv_rows p s ((numbering s.val).symm i) ((numbering s.val).symm j)).trans <|
    (by rw [← included_index, ← included_index, ← active_orbit_iff, orbitRel_apply, mem_orbit_iff])

theorem different_profiles (p : Params n h t) {s r : Profile n h t}
    (i : Fin (L s.val)) (j : Fin (L r.val))
    (iso : Nonempty ((build p s i).val ≃g (build p r j).val)) : s = r :=
  let T := (numbering s.val).symm i
  let U := (numbering r.val).symm j
  have e : Nonempty ((deleted s T)ᶜ ≃g (deleted r U)ᶜ) := iso
  have de : Nonempty (deleted s T ≃g deleted r U) :=
    by simpa only [compl_compl] using
      (show Nonempty ((deleted s T)ᶜᶜ ≃g (deleted r U)ᶜᶜ) from ⟨opp e.some⟩)
  Subtype.ext ((profile_deleted s T).symm.trans
    ((iso_prof de.some).trans (profile_deleted r U)))

theorem zero_row (s : Fin n → ℕ) (zero : L s = 0)
    (q : Shapes (aSize s (need s))) : coefficient (aNeed s (need s)) q = 0 :=
  impossible_type _ _ ⟨fun r => Nat.not_lt_zero _ (lt_of_lt_of_eq (activeNumber s r).isLt zero)⟩ q


theorem empty_tuple (s : Fin n → ℕ) (empty : IsEmpty (Active s (need s))) :
    term s = 1 :=
  have uniq : Subsingleton (ActiveRow s) :=
    ⟨fun _ _ => Subtype.ext (Finset.ext fun e => (empty.false e.val.1.1).elim)⟩
  let r : ActiveRow s := ⟨∅,fun v => (empty.false v.1).elim⟩
  have uniqQ : Subsingleton (ActiveClass s) :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg (Quotient.mk _) (uniq.elim a b)⟩
  (row_formula (aSize s (need s)) (aNeed s (need s))).symm.trans
    (Nat.card_eq_one_iff_unique.mpr ⟨uniqQ,⟨Quotient.mk _ r⟩⟩)

/-- Take cardinalities on the active version of the displayed equivalence. -/
theorem count_ordinary (p : Params n h t) :
    Nat.card (Quotient (rel n)) =
      ∑ s : Profile n h t,
        (∑ q : Shapes (aSize s.val (need s.val)),
          (∏ i, multiplicity (q i)) * coefficient (aNeed s.val (need s.val)) q) /
          (∏ i, (aSize s.val (need s.val) i).factorial) :=
  (Nat.card_congr (ordinaryClasses p)).trans <| Nat.card_sigma.trans <|
    Finset.sum_congr rfl fun s _ => row_formula (aSize s.val (need s.val)) (aNeed s.val (need s.val))


/-- One order, one set of parameters and one list of profiles in all conclusions. -/
theorem recovery_and_count (hn : 3 ≤ n) (nt : ∀ k : ℕ, n ≠ k*(k+1)/2) :
    ∃ h t, ∃ p : Params n h t,
      (∀ G : SimpleGraph (Fin n), MaximalLocal G ↔
        ∃ s : Profile n h t, ∃ i : Fin (L s.val), Nonempty ((build p s i).val ≃g G)) ∧
      Nonempty ((Σ s : Profile n h t, Assignment s.val × Fin (L s.val)) ≃ Opt n) ∧
      (∀ s : Profile n h t, Nonempty (ActiveRow s.val ≃ Fin (L s.val))) ∧
      (∀ G H : SimpleGraph (Fin n), ∀ [_a : DecidableRel G.Adj] [_b : DecidableRel H.Adj],
        ((Three.actualMap G H).isSome = true ↔ Nonempty (G ≃g H)) ∧
        ∀ g, Three.actualMap G H = some g → ∃ e : G ≃g H, ∀ x, e x = g x) ∧
      Nonempty (Quotient (rel n) ≃ (Σ s : Profile n h t, ActiveClass s.val)) ∧
      Nat.card (Quotient (rel n)) = ∑ s : Profile n h t,
        partitionSum (aSize s.val (need s.val)) (aNeed s.val (need s.val)) :=
  let ⟨h,t,p⟩ := params_exist hn nt
  ⟨h,t,p,exhaustive p,⟨fromCodes p⟩,fun s => ⟨activeNumber s.val⟩,
    fun G H _ _ => ⟨Three.actualMap_iff G H,fun _ => Three.actualMap_sound G H⟩,
    ⟨ordinaryClasses p⟩,count_ordinary p⟩

end P29.Profiles
end
