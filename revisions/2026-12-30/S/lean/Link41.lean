import Join41

namespace P29.G41
open Finset Orbits Profiles Profiles.G41 Irregular29
open scoped Classical
noncomputable section
variable {n h t : ℕ}

/-- Link executable codes, including n-only input, to the actual finite sum. -/
theorem digit_inj : Function.Injective (@digits h) := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,i,j,k⟩ eq
  simpa only [digits,Prod.mk.injEq,Fin.ext_iff] using eq

theorem code_image (p : Params n h t) :
    (fromOrder n).Nodup ∧ (fromOrder n).toFinset =
        (univ : Finset (Profile n h t)).image (fun r => digits (shortCode r)) := by
  have e : fromOrder n = (emit n h t).map digits := by
    unfold fromOrder
    rw [(height_eq p).1]
    dsimp only
    rw [(height_eq p).2]
  rw [e]
  refine ⟨List.Nodup.map digit_inj (emit_nodup _ _ _),?_⟩
  ext a
  simp only [List.mem_toFinset,List.mem_map,emit_spec p,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,⟨r,rfl⟩,rfl⟩

def codeEquiv (p : Params n h t) :
    Profile n h t ≃ ↥(fromOrder n).toFinset :=
  Equiv.ofBijective
    (fun r => ⟨digits (shortCode r),by rw [(code_image p).2]; exact mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ e => short_injective p (digit_inj (congrArg Subtype.val e)),
      fun c => by
        have he := c.property
        simp only [(code_image p).2] at he
        obtain ⟨r,_,hr⟩ := mem_image.mp he
        exact ⟨r,Subtype.ext hr⟩⟩

theorem sum_codes (p : Params n h t) (f : Profile n h t → ℕ) :
    (∑ c : ↥(fromOrder n).toFinset, f ((codeEquiv p).symm c)) = ∑ r, f r :=
  Fintype.sum_equiv (codeEquiv p).symm _ _ (fun _ => rfl)

theorem code_cost (p : Params n h t) :
    (∑ c : ↥(fromOrder n).toFinset, (perRow ((codeEquiv p).symm c)).1) = N n ∧
    (∑ c : ↥(fromOrder n).toFinset, (perRow ((codeEquiv p).symm c)).2) ≤ gateCap h :=
  ⟨(sum_codes p (fun r => (perRow r).1)).trans (exact_total p),
    (sum_codes p (fun r => (perRow r).2)).trans_le (total_bound p)⟩

theorem low_legal (r : Profile n h t) : Legal (Profiles.low r) := by
  have a := capacity_ext r (h-2+1)
  have b := capacity_ext r (h-2)
  refine ⟨?_,?_,fun i => (tail_small r i).1⟩ <;> simp only [Profiles.low,lv] <;> omega

theorem surplus (p : Params n h t) (r : Profile n h t) :
    excessOf r ≤ Scalar.slack h t (base h t) ∧
    Irregular29.weight (h-2) (Profiles.low r) ≤ (h : ℤ)-t+2 ∧
    (0 < (Profiles.low r).u 1 → 0 < Scalar.slack h t (base h t)) := by
  have hh := p.height
  have ht : 1 ≤ (t : ℤ) := by exact_mod_cast p.pos
  have hd : (t : ℤ) < h := by exact_mod_cast p.lt
  have he : Irregular29.weight (h-2) (Profiles.low r) + excessOf r =
    Scalar.minimum h t + Scalar.slack h t (base h t) := r.property.test.2.2.1
  have v := (high_shape r).1
  have h0 : excessOf r ≤ cut h t (h-2) (Profiles.low r) := r.property.test.1
  have h1 : 0 ≤ cut h t (h-2) (Profiles.low r) := by omega
  have hq := Scalar.minimal (n := h-2) (h := h) (t := t) ⟨low_legal r,h1⟩
  have hs := (Scalar.bounds h t (base h t) ht 0).small
  have hl := (Scan.bounds ht hd).2
  refine ⟨by omega,by omega,?_⟩
  intro hu
  have hk : 1 < h-2 := by
    have hu' := capacity_ext r (h-2-1-1)
    simp only [Profiles.low,lv] at hu
    omega
  have imp := split_improves (h := h) ht (low_legal r) hu hk
  have lo := Scalar.minimal (n := h-2) (h := h) (t := t)
    ⟨split_legal (low_legal r) hu,(h1.trans imp.le)⟩
  rw [split_weight _ hk] at lo
  omega

/-- Every partial binomial accumulation of every intermediate layer. -/
theorem branch_bits {J : Type*} [LinearOrder J] [Fintype J] {s : J → ℕ}
    (q : Shapes s) (d : J → ℕ) (p : Pairs q) (ps : List (Pairs q))
    (nd : (p :: ps).Nodup) (x : Grid (goal q d))
    (A : Finset ℕ) (sub : A ⊆ range (modulus q p + 1)) :
    (∑ k ∈ A, (modulus q p).choose k *
      fetch (goal q d) (run (modulus q) (delta q) (goal q d) ps).1 (coord x - k • delta q p)) ≤
        2^((Fintype.card (Point s))^2) := by
  refine (sum_le_sum_of_subset sub).trans ?_
  exact saved_bits q d (p :: ps) nd x

theorem all_n (n : ℕ) (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, Params n h t ∧ h = height n ∧ t = n - tri h ∧
      (fromOrder n).Nodup ∧ (fromOrder n).length ≤ R h ∧
      (total n h t).1 = N n ∧ (total n h t).2 ≤ gateCap h ∧
      gateBits n h t ≤ 2^(4+2*W (h+1)+M h+W (h+3)*M h) *
        (5+4*(M h)^2) * (pitch n h)^2 ∧
      W (Nat.card (Opt n)) ≤ B n h ∧ W (N n) ≤ B n h := by
  obtain ⟨h,t,p⟩ := params_exist hn nt
  obtain ⟨e,b,c⟩ := count_and_cost p
  refine ⟨h,t,p,(height_eq p).1.symm,(height_eq p).2.symm,(code_image p).1,?_,e,b,c,outputs p⟩
  rw [← List.toFinset_card_of_nodup (code_image p).1,← Fintype.card_coe,
    ← Fintype.card_congr (codeEquiv p)]
  exact quadratic_list p

end
end P29.G41
