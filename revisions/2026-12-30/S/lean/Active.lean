import PartitionRow

namespace P29.Orbits
open Equiv MulAction
noncomputable section

variable {J : Type*} [LinearOrder J] (s needs : J → ℕ)

abbrev Active := {i : J // 0 < s i ∧ 0 < needs i}
abbrev aSize (i : Active s needs) := s i.val
abbrev aNeed (i : Active s needs) := needs i.val

def includePoint : Point (aSize s needs) ↪ Point s where
  toFun v := ⟨v.1.val, v.2⟩
  inj' := fun _ _ h => Sigma.ext (Subtype.ext (Sigma.ext_iff.mp h).1) (Sigma.ext_iff.mp h).2

def includeEdge : Candidate (aSize s needs) ↪ Candidate s where
  toFun e := ⟨(includePoint s needs e.val.1, includePoint s needs e.val.2), e.property⟩
  inj' := fun _ _ h => Subtype.ext <| Prod.ext
    ((includePoint s needs).injective (congrArg (fun e : Candidate s => e.val.1) h))
    ((includePoint s needs).injective (congrArg (fun e : Candidate s => e.val.2) h))

@[simp] theorem include_left (e : Candidate (aSize s needs)) :
    (includeEdge s needs e).val.1 = includePoint s needs e.val.1 := rfl

@[simp] theorem include_right (e : Candidate (aSize s needs)) :
    (includeEdge s needs e).val.2 = includePoint s needs e.val.2 := rfl

theorem degree_include (T : Finset (Candidate (aSize s needs))) (v : Point (aSize s needs)) :
    degreeAt s (T.map (includeEdge s needs)) (includePoint s needs v) =
      degreeAt (aSize s needs) T v := by
  simp [degreeAt, Finset.filter_map, Function.comp_def]
  exact congrArg₂ (· + ·) (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl))
    (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl))

omit [LinearOrder J] in
theorem size_pos (v : Point s) : 0 < s v.1 := Nat.zero_lt_of_lt v.2.isLt

omit [LinearOrder J] in
theorem excluded (v : Point s) (hv : ¬0 < needs v.1) (w : Point (aSize s needs)) :
    includePoint s needs w ≠ v :=
  fun e => hv (e ▸ (show 0 < needs (includePoint s needs w).1 from w.1.property.2))

theorem degree_excluded (T : Finset (Candidate (aSize s needs)))
    (v : Point s) (hv : ¬0 < needs v.1) :
    degreeAt s (T.map (includeEdge s needs)) v = needs v.1 := by
  simp [degreeAt, Finset.filter_map, Function.comp_def, excluded s needs v hv,
    Nat.eq_zero_of_not_pos hv]

def includeRow (R : Row (aSize s needs) (aNeed s needs)) : Row s needs :=
  ⟨R.val.map (includeEdge s needs), fun v =>
    if h : 0 < needs v.1 then
      let w : Point (aSize s needs) := ⟨⟨v.1, size_pos s v, h⟩, v.2⟩
      (degree_include s needs R.val w).trans (R.property w)
    else degree_excluded s needs R.val v h⟩

theorem row_edge_in_range (R : Row s needs) (e : Candidate s) (he : e ∈ R.val) :
    ∃ f, includeEdge s needs f = e :=
  have h₁ : 0 < needs e.val.1.1 := by
    rw [← R.property, degreeAt]
    exact Nat.add_pos_left (Finset.card_pos.mpr ⟨e, (Finset.mem_filter (p := fun f : Candidate s => f.val.1 = e.val.1)).mpr ⟨he, rfl⟩⟩) _
  have h₂ : 0 < needs e.val.2.1 := by
    rw [← R.property, degreeAt]
    exact Nat.add_pos_right _ (Finset.card_pos.mpr ⟨e, (Finset.mem_filter (p := fun f : Candidate s => f.val.2 = e.val.2)).mpr ⟨he, rfl⟩⟩)
  let u : Point (aSize s needs) := ⟨⟨e.val.1.1, size_pos s e.val.1, h₁⟩, e.val.1.2⟩
  let v : Point (aSize s needs) := ⟨⟨e.val.2.1, size_pos s e.val.2, h₂⟩, e.val.2.2⟩
  ⟨⟨(u, v), e.property⟩, rfl⟩

theorem includeRow_bijective : Function.Bijective (includeRow s needs) :=
  ⟨fun _ _ h => Subtype.ext <| Finset.map_injective (includeEdge s needs)
      (congrArg Subtype.val h),
    fun R =>
      let T := R.val.preimage (includeEdge s needs) (includeEdge s needs).injective.injOn
      have hT : T.map (includeEdge s needs) = R.val :=
        Finset.ext fun e => Finset.mem_map.trans <|
          ⟨fun ⟨_, hf, he⟩ => he ▸ Finset.mem_preimage.mp hf,
            fun he =>
              let ⟨f,hf⟩ := row_edge_in_range s needs R e he
              ⟨f, Finset.mem_preimage.mpr (hf.symm ▸ he), hf⟩⟩
      have hd : ∀ w, degreeAt (aSize s needs) T w = aNeed s needs w.1 :=
        fun w => (degree_include s needs T w).symm.trans
          ((congrArg (fun S => degreeAt s S (includePoint s needs w)) hT).trans
            (R.property (includePoint s needs w)))
      ⟨⟨T, hd⟩, Subtype.ext hT⟩⟩

def restrictGroup (g : Gamma s) : Gamma (aSize s needs) := fun i => g i.val

omit [LinearOrder J] in
theorem restrictGroup_surj : Function.Surjective (restrictGroup s needs) :=
  fun u =>
    let g : Gamma s := fun i =>
      if h : 0 < s i ∧ 0 < needs i then u ⟨i,h⟩ else 1
    ⟨g, funext fun i => dif_pos i.property⟩

theorem restrict_intertwines (g : Gamma s) (R : Row (aSize s needs) (aNeed s needs)) :
    includeRow s needs (restrictGroup s needs g • R) = g • includeRow s needs R :=
  Subtype.ext <| calc
    _ = _ := Finset.map_map (moveEdge _ (restrictGroup s needs g)).toEmbedding
      (includeEdge s needs) R.val
    _ = _ := (Finset.map_map (includeEdge s needs) (moveEdge s g).toEmbedding R.val).symm

theorem active_orbit_iff (T R : Row (aSize s needs) (aNeed s needs)) :
    orbitRel (Gamma (aSize s needs)) _ T R ↔
    orbitRel (Gamma s) _ (includeRow s needs T) (includeRow s needs R) :=
  (orbitRel_apply.trans mem_orbit_iff).trans <|
    Iff.trans
      ⟨fun ⟨u,hu⟩ =>
        let ⟨g,hg⟩ := restrictGroup_surj s needs u
        ⟨g, (restrict_intertwines s needs g R).symm.trans (congrArg (includeRow s needs)
          ((congrArg (· • R) hg).trans hu))⟩,
      fun ⟨g,hg⟩ => ⟨restrictGroup s needs g, (includeRow_bijective s needs).1
        ((restrict_intertwines s needs g R).trans hg)⟩⟩
      (orbitRel_apply.trans mem_orbit_iff).symm

def activeOrbits :
    Quotient (orbitRel (Gamma (aSize s needs)) (Row (aSize s needs) (aNeed s needs))) ≃
      Quotient (orbitRel (Gamma s) (Row s needs)) :=
  Quotient.congr (Equiv.ofBijective _ (includeRow_bijective s needs)) (active_orbit_iff s needs)

variable [Fintype J]

theorem active_formula :
    Nat.card (Quotient (orbitRel (Gamma s) (Row s needs))) =
      partitionSum (fun i : Active s needs => s i.val) (fun i => needs i.val) :=
  (Nat.card_congr (activeOrbits s needs).symm).trans
    (row_formula (aSize s needs) (aNeed s needs))

theorem active_table_formula {R : Type*} [Fintype R] {I : R → Type*}
    [∀ r, LinearOrder (I r)] [∀ r, Fintype (I r)] (sz need : ∀ r, I r → ℕ) :
    Nat.card (Σ r, Quotient (orbitRel (Gamma (sz r)) (Row (sz r) (need r)))) =
      ∑ r, partitionSum (aSize (sz r) (need r)) (aNeed (sz r) (need r)) :=
  Nat.card_sigma.trans <| Finset.sum_congr rfl fun r _ => active_formula (sz r) (need r)

end
end P29.Orbits
