import Manuscript

/-! The concrete conventions of §3. The old numbering need not use the
same ranks. The denominator and the space of labelled graphs are unchanged. -/
namespace P29.Profiles
open Orbits Standard SimpleGraph Finset MulAction
open scoped Classical
noncomputable section

variable {n h t : ℕ} {s : Fin n → ℕ}

def increasing (b : Assignment s) : Point s ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i =>
    (Fintype.orderIsoFinOfCardEq {x // b.val x = i} (b.property i)).toEquiv).trans
    (Equiv.sigmaFiberEquiv b.val)

theorem increasing_class (b : Assignment s) (x : Point s) :
    b.val (increasing b x) = x.1 :=
  ((Fintype.orderIsoFinOfCardEq {v // b.val v = x.1} (b.property x.1)) x.2).property

theorem increasing_strict (b : Assignment s) (i : Fin n) {j k : Fin (s i)} (lt : j < k) :
    increasing b ⟨i,j⟩ < increasing b ⟨i,k⟩ :=
  (Fintype.orderIsoFinOfCardEq {v // b.val v = i} (b.property i)).strictMono lt

theorem align_order (b : Assignment s) :
    ∃ σ : Gamma s, ∀ x, rename s σ ((increasing b).symm x) = (assignmentOrder b).symm x :=
  let e := (increasing b).trans (assignmentOrder b).symm
  have he : ∀ x, (e x).1 = x.1 :=
    fun x => (assigned_inv b (increasing b x)).trans (increasing_class b x)
  let ⟨σ,hσ⟩ := acts_by_classes s e he
  ⟨σ,fun x => (hσ _).trans (congrArg (assignmentOrder b).symm
    ((increasing b).apply_symm_apply x))⟩


def alignRows (b : Assignment s) : Real s ≃ Real s :=
  MulAction.toPerm (align_order b).choose

theorem sorted_lift (b : Assignment s) (r : Real s) :
    lifted b (alignRows b r) = (graph r).comap (increasing b).symm :=
  SimpleGraph.ext <| funext fun x => funext fun y => propext <|
    have ha := (align_order b).choose_spec
    have hg := adj_smul s (align_order b).choose r ((increasing b).symm x)
      ((increasing b).symm y)
    by rw [ha x,ha y] at hg; exact hg

def pointKey (x : Point s) : ℕ ×ₗ ℕ := toLex (x.1.val,x.2.val)

theorem point_inj : Function.Injective (@pointKey n s) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  obtain ⟨hi,hx⟩ := Prod.mk.inj (toLex_inj.mp eq)
  have ij : i = j := Fin.ext hi
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hx)

def edgeKey (e : Candidate s) : (ℕ ×ₗ ℕ) ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (pointKey e.val.1,pointKey e.val.2)

theorem edge_inj : Function.Injective (@edgeKey n s) :=
  fun _ _ e => Subtype.ext (Prod.ext
    (point_inj (Prod.mk.inj (toLex_inj.mp e)).1)
    (point_inj (Prod.mk.inj (toLex_inj.mp e)).2))


def before (e f : Candidate s) := edgeKey e ≤ edgeKey f

instance decBefore : DecidableRel (@before n s) :=
  fun e f => inferInstanceAs (Decidable (edgeKey e ≤ edgeKey f))
instance transBefore : IsTrans _ (@before n s) := ⟨fun _ _ _ h k => le_trans h k⟩
instance antiBefore : Std.Antisymm (@before n s) :=
  ⟨fun _ _ h k => edge_inj (le_antisymm h k)⟩
instance totalBefore : Std.Total (@before n s) := ⟨fun _ _ => le_total _ _⟩

def orderedEdges (s : Fin n → ℕ) := (available s).sort before

theorem ordered_spec (s : Fin n → ℕ) :
    (orderedEdges s).Pairwise before ∧ (orderedEdges s).Nodup ∧
    (orderedEdges s).toFinset = available s :=
  ⟨pairwise_sort _ _,sort_nodup _ _,sort_toFinset _ _⟩

theorem ordered_total (s : Fin n → ℕ) :
    DP.count (w s) (orderedEdges s) (DP.signed (request s)) = L s := by
  rw [L,DP.count_eq_card (ordered_spec s).2.1,DP.count_eq_card (available s).nodup_toList]
  simp only [DP.feasible,(ordered_spec s).2.2,toList_toFinset]

def orderedNumber (s : Fin n → ℕ) : Real s ≃ Fin (L s) :=
  let es := orderedEdges s
  have valid (T : Finset (Candidate s)) :
      (∀ v, degreeAt s T v = need s v.1) ↔
      T ⊆ es.toFinset ∧ (∑ e ∈ T, w s e) = DP.signed (request s) :=
    by simpa only [es,(ordered_spec s).2.2,toList_toFinset] using valid_choice s T
  (Equiv.subtypeEquiv (Equiv.refl _) valid).trans <|
    (DP.coding _ _ (ordered_spec s).2.1 _).trans (finCongr (ordered_total s))


def orderedCodes (p : Params n h t) :
    (Σ r : Profile n h t, Σ _b : Assignment r.val, Fin (L r.val)) ≃ Opt n :=
  (Equiv.sigmaCongrRight fun r : Profile n h t =>
    (Equiv.sigmaCongrRight fun b : Assignment r.val =>
      (orderedNumber r.val).symm.trans (alignRows b)).trans
        (Equiv.sigmaEquivProd _ _)).trans (labelledEquiv p)

theorem ordered_output (p : Params n h t) (r : Profile n h t)
    (b : Assignment r.val) (i : Fin (L r.val)) :
    (orderedCodes p ⟨r,b,i⟩).val =
      ((graph ((orderedNumber r.val).symm i)).comap (increasing b).symm)ᶜ :=
  congrArg Compl.compl (sorted_lift b _)

theorem ordered_recovery (p : Params n h t) (G : Opt n) :
    ∃! z : Σ r : Profile n h t, Σ _b : Assignment r.val, Fin (L r.val),
      G.val = ((graph ((orderedNumber z.1.val).symm z.2.2)).comap
        (increasing z.2.1).symm)ᶜ :=
  let e := orderedCodes p
  ⟨e.symm G, (congrArg Subtype.val (e.apply_symm_apply G)).symm.trans
    (ordered_output p _ _ _),
   fun _ hz => e.injective ((Subtype.ext ((ordered_output p _ _ _).trans hz.symm)).trans
     (e.apply_symm_apply G).symm)⟩


def orderedActive (s : Fin n → ℕ) : Fin (L s) ≃ ActiveRow s :=
  (orderedNumber s).symm.trans
    (Equiv.ofBijective _ (includeRow_bijective s (need s))).symm

theorem ordered_include (i : Fin (L s)) :
    includeRow s (need s) (orderedActive s i) = (orderedNumber s).symm i :=
  (Equiv.ofBijective _ (includeRow_bijective s (need s))).apply_symm_apply _

theorem ordered_iso (p : Params n h t) (r : Profile n h t)
    (b c : Assignment r.val) (i j : Fin (L r.val)) :
    Nonempty ((orderedCodes p ⟨r,b,i⟩).val ≃g (orderedCodes p ⟨r,c,j⟩).val) ↔
      ∃ σ : Gamma (aSize r.val (need r.val)),
        σ • orderedActive r.val i = orderedActive r.val j := by
  rw [ordered_output,ordered_output,← mem_orbit_iff,← orbitRel_apply,
    active_orbit_iff,ordered_include,ordered_include,orbitRel_apply,mem_orbit_iff]
  refine Iff.trans ?_ (iso_iff r.val label inj r.property.capacity
    ((orderedNumber r.val).symm i) ((orderedNumber r.val).symm j))
  let e := Iso.comap (increasing b).symm (graph ((orderedNumber r.val).symm i))
  let f := Iso.comap (increasing c).symm (graph ((orderedNumber r.val).symm j))
  exact ⟨fun ⟨u⟩ => by
    have k := opp u
    rw [compl_compl,compl_compl] at k
    exact ⟨e.symm.trans (k.trans f)⟩,
    fun ⟨v⟩ => ⟨opp (e.trans (v.trans f.symm))⟩⟩

end
end P29.Profiles
