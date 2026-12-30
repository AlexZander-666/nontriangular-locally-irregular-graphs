import Main29
import Rotation

/-! Size bounds on the numerical list itself, including impossible profiles. -/
namespace P29.Profiles
open Irregular29 Orbits Finset
open scoped Classical
noncomputable section
variable {n h t : ℕ}

theorem extend_at (s : Fin n → ℕ) (i : Fin n) : extend s (label i) = (s i : ℤ) :=
  by simp [extend,label,i.isLt]

theorem capacity_ext (s : Profile n h t) (j : ℕ) :
    0 ≤ extend s.val j ∧ extend s.val j ≤ (j : ℤ) := by
  unfold extend
  split
  · rename_i hj
    have hc := s.property.capacity ⟨j-1,by omega⟩
    simp only [label] at hc
    omega
  · omega

def excessOf (s : Profile n h t) := Irregular29.weight n (uv (extend s.val) h)

theorem high_shape (s : Profile n h t) :
    let v := excessOf s
    let f := extend s.val
    (v = 0 ∨ v = 1 ∨ v = 2) ∧ v = f (h+1) + 2*f (h+2) ∧
    f (h+1) ≤ 2 ∧ f (h+2) ≤ 1 ∧
    (0 < f (h+1) → 1 ≤ v) ∧ (0 < f (h+2) → 2 ≤ v) :=
  have hr := s.property.test.2.2.2.1.1
  by unfold Rows at hr; simp only [uv,excessOf] at *; omega


theorem numerical_span (p : Params n h t) (s : Profile n h t) :
    Width.active (extend s.val) n ⊆ Icc (h+(excessOf s).toNat-4) (h+(excessOf s).toNat) := by
  have hh := p.height
  obtain ⟨k,rfl⟩ := (show ∃ k, h = k+2 from ⟨h-2,by omega⟩)
  have hs := high_shape s
  exact Width.span (n := k) hs.1
    (fun j hj he => (s.property.test.2.2.2.2.1 j hj
      (by simp only [lv,Nat.add_sub_cancel]; omega)).1)
    hs.2.2.2.2.1 hs.2.2.2.2.2 s.property.test.2.2.2.1.2

theorem numerical_width (p : Params n h t) (s : Profile n h t) :
    Fintype.card (Active s.val (need s.val)) ≤ 5 ∧
      (∀ i : Active s.val (need s.val), label i.val ≤ h+2) := by
  let J := Width.active (extend s.val) n
  have mem (i : Active s.val (need s.val)) : label i.val ∈ J :=
    mem_filter.mpr ⟨mem_range.mpr (by unfold label; omega),
      by rw [extend_at]; have hv := i.property; unfold need at hv; omega⟩
  let f : Active s.val (need s.val) → ↥J := fun i => ⟨_,mem i⟩
  have inject : Function.Injective f := fun _ _ he =>
    Subtype.ext (inj (congrArg Subtype.val he))
  have width := (Width.five (numerical_span p s)).1
  have card := Fintype.card_le_of_injective f inject
  rw [Fintype.card_coe] at card
  exact ⟨card.trans width,fun i =>
    have hu := (mem_Icc.mp (numerical_span p s (mem i))).2
    have hv := (high_shape s).1
    by omega⟩


theorem numerical_mass (p : Params n h t) (s : Profile n h t) :
    Fintype.card (Point (aSize s.val (need s.val))) ≤ 5 * (h+2) :=
  have w := numerical_width p s
  calc
    _ = ∑ i : Active s.val (need s.val), s.val i.val := by
      simp only [Point,Fintype.card_sigma,Fintype.card_fin,aSize]
    _ ≤ ∑ _i : Active s.val (need s.val), (h+2) :=
      sum_le_sum fun i _ => (s.property.capacity i.val).trans (w.2 i)
    _ = Fintype.card (Active s.val (need s.val)) * (h+2) :=
      by rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ w.1

def low (s : Profile n h t) := lv (extend s.val) (h-2)

theorem tail_small (s : Profile n h t) (i : ℕ) :
    0 ≤ (low s).u i ∧ (low s).u i ≤ (h : ℤ) ∧
    (i = 1 → (low s).u i ≤ 1) ∧ (2 ≤ i → (low s).u i = 0) := by
  have bounds := capacity_ext s (h-2-1-i)
  have cond : 0 < (low s).u i → i ≠ 0 → i = 1 ∧ excessOf s = 0 ∧ (low s).u i = 1 :=
    fun hi => (s.property.test.2.2.2.2.1 i
      (by by_contra h'; have hz : h-2-1-i = 0 := by omega
          simp only [low,lv,hz] at hi; rw [hz] at bounds; omega) hi).2
  simp only [low,lv] at *
  omega


/-- Two growing coordinates, one bit and the two high multiplicities.
The latter two give a slightly loose six-slot code for four shapes. -/
abbrev Short (h : ℕ) := Fin (h+1) × Fin (h+1) × Fin 2 × Fin 3 × Fin 2

def shortCode (s : Profile n h t) : Short h :=
  ⟨⟨(low s).b.toNat,by
     have hb := capacity_ext s (h-2)
     simp only [low,lv]; omega⟩,
   ⟨((low s).u 0).toNat,by have := tail_small s 0; omega⟩,
   ⟨((low s).u 1).toNat,by have := tail_small s 1; omega⟩,
   ⟨(extend s.val (h+1)).toNat,by have := (high_shape s).2.2.1; omega⟩,
   ⟨(extend s.val (h+2)).toNat,by have := (high_shape s).2.2.2.1; omega⟩⟩

theorem read_short {s r : Profile n h t} (e : shortCode s = shortCode r) :
    (low s).b = (low r).b ∧ (low s).u = (low r).u ∧
    extend s.val (h+1) = extend r.val (h+1) ∧
    extend s.val (h+2) = extend r.val (h+2) := by
  simp only [shortCode,Prod.mk.injEq,Fin.mk.injEq] at e
  refine ⟨?_,funext fun i => ?_,?_,?_⟩
  · have es := capacity_ext s (h-2)
    have er := capacity_ext r (h-2)
    have eb := e.1
    simp only [low,lv] at eb ⊢
    omega
  · have es := tail_small s i
    have er := tail_small r i
    by_cases hi : i = 0
    · subst i; omega
    by_cases hj : i = 1
    · subst i; omega
    omega
  · have := (capacity_ext s (h+1)).1
    have := (capacity_ext r (h+1)).1
    omega
  · have := (capacity_ext s (h+2)).1
    have := (capacity_ext r (h+2)).1
    omega


theorem recover_low {s r : Profile n h t} (e : shortCode s = shortCode r) :
    low s = low r ∧ extend s.val h = extend r.val h := by
  obtain ⟨eb,eu,ep,eq⟩ := read_short e
  have ev : excessOf s = excessOf r :=
    (high_shape s).2.1.trans (by rw [ep,eq,← (high_shape r).2.1])
  have budget (w : Profile n h t) :
      Irregular29.weight (h-2) (low w) + excessOf w =
        Scalar.minimum h t + Scalar.slack h t (base h t) := w.property.test.2.2.1
  have ew := (budget s).trans (budget r).symm
  simp only [Irregular29.weight,eb,eu,ev] at ew
  have ea : (low s).a = (low r).a := by omega
  have el : low s = low r := by
    generalize low s = x, low r = y at ea eb eu ⊢
    cases x; cases y; congr
  have center (w : Profile n h t) : extend w.val h =
      (t : ℤ) + (low w).a + (low w).b + accum (h-2) (low w).u -
        extend w.val (h+1) - extend w.val (h+2) := by
    have hr := w.property.test.2.2.2.1.1
    simp only [Rows,uv,low] at hr ⊢
    omega
  exact ⟨el,(center s).trans (by rw [el,ep,eq,← center])⟩


theorem short_injective (p : Params n h t) :
    Function.Injective (@shortCode n h t) := by
  intro s r eq
  have hh := p.height
  have upper (w : Profile n h t) (j : ℕ) (hj : h+3 ≤ j) (jn : j ≤ n) :
      extend w.val j = 0 := by
    have ht : extend w.val (h+(j-(h+3)+3)) = 0 :=
      w.property.test.2.2.2.1.2 _ (by omega)
    rwa [show h+(j-(h+3)+3) = j by omega] at ht
  have agree (j : ℕ) (jn : j ≤ n) : extend s.val j = extend r.val j := by
    obtain ⟨el,ec⟩ := recover_low eq
    obtain ⟨_,_,ep,eq'⟩ := read_short eq
    by_cases ht : h+3 ≤ j
    · exact (upper s j ht jn).trans (upper r j ht jn).symm
    have a := congrArg Vec.a el
    have b := congrArg Vec.b el
    have u := congrFun (congrArg Vec.u el) (h-2-1-j)
    simp only [low,lv] at a b u
    by_cases small : j < h-2
    · rw [show h-2-1-(h-2-1-j) = j by omega] at u
      omega
    rcases (show j = h-2 ∨ j = h-2+1 ∨ j = h ∨ j = h+1 ∨ j = h+2 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> omega
  exact Subtype.ext (funext fun i => Int.ofNat_inj.mp
    ((extend_at s.val i).symm.trans ((agree (label i) i.isLt).trans (extend_at r.val i))))

theorem quadratic_list (p : Params n h t) :
    Fintype.card (Profile n h t) ≤ 12 * (h+1)^2 :=
  (Fintype.card_le_of_injective _ (short_injective p)).trans_eq
    (by simp only [Short,Fintype.card_prod,Fintype.card_fin]; ring)

end
end P29.Profiles

namespace P29.Three
open Finset Orbits Profiles

theorem distinct_lists (start : ℕ) : rotation start ≠ rotation (start+1) :=
  by unfold rotation; split_ifs <;> first | contradiction | omega | decide

variable {n h t : ℕ} {C : Type*} [DecidableEq C]

theorem refined_cell (par : Params n h t) (s : Profile n h t)
    (d : Point (aSize s.val (need s.val)) → C)
    (sub : ∀ x y, d x = d y → x.1 = y.1) (k : C) :
    (univ.filter fun y => d y = k).card ≤ h+2 := by
  rw [← card_range (h+2)]
  refine card_le_card_of_injOn (fun y => y.2.val) ?_ ?_
  · intro y _
    exact mem_range.mpr (y.2.isLt.trans_le
      ((s.property.capacity y.1.val).trans ((numerical_width par s).2 y.1)))
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    have eq : i = j := sub _ _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext he)


theorem table_bound (par : Params n h t) (s : Profile n h t)
    (G H : SimpleGraph (Point (aSize s.val (need s.val))))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c d : Point (aSize s.val (need s.val)) → C)
    (sub : ∀ x y, d x = d y → x.1 = y.1)
    (pin : Point (aSize s.val (need s.val)) → Point (aSize s.val (need s.val)) → Prop)
    [DecidableRel pin] (p : Point (aSize s.val (need s.val)) → Part)
    (f : Row (Y := Point (aSize s.val (need s.val))) p .fixed)
    (i : Part) (hi : i ≠ .fixed) (ns : List ℕ)
    (split : Fintype.card {x // p x = i} = colorLoad i 0 ns) :
    (rows G H c d pin f i).card ≤ (h+2)^((ns.sum+2)/3) := by
  unfold rows
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  have prodBound := prod_le_prod (s := (univ : Finset {x // p x = i}))
    (fun x _ => Nat.zero_le _) (fun x _ => refined_cell par s d sub (c x.val))
  refine prodBound.trans ?_
  rw [prod_const,card_univ,split]
  exact Nat.pow_le_pow_right (by omega) (continuous_bound i hi 0 ns).2

end P29.Three
