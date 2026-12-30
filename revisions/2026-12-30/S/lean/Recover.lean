import Masked

/-! Return the actual map from a common set bit, for arbitrary tables and pins. -/
namespace P29.Three
open Finset SimpleGraph

section
variable {A B : Type*} (ok : A → B → Bool) (bs : List B)

/-- Search only pairs. Both mask lists are prepared before this call. -/
def pickPair : List A → Option (A × B)
  | [] => none
  | a :: as => match bs.find? (ok a) with
    | some b => some (a,b)
    | none => pickPair as

theorem pick_sound {as : List A} {a : A} {b : B}
    (h : pickPair ok bs as = some (a,b)) :
    a ∈ as ∧ b ∈ bs ∧ ok a b = true := by
  induction as with
  | nil => contradiction
  | cons x xs ih =>
    cases eq : bs.find? (ok x) with
    | none =>
      have t := ih (by simpa only [pickPair,eq] using h)
      exact ⟨List.mem_cons_of_mem _ t.1,t.2⟩
    | some y =>
      have e : (x,y) = (a,b) := Option.some.inj (by simpa only [pickPair,eq] using h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (show x ∈ x :: xs ∧ y ∈ bs ∧ ok x y = true from
        ⟨List.mem_cons_self,List.mem_of_find?_eq_some eq,List.find?_some eq⟩)


theorem pick_complete {as : List A} {a : A} {b : B}
    (ha : a ∈ as) (hb : b ∈ bs) (h : ok a b = true) :
    ∃ u v, pickPair ok bs as = some (u,v) := by
  induction as with
  | nil => contradiction
  | cons x xs ih =>
    cases eq : bs.find? (ok x) with
    | some y => exact ⟨x,y,by simp only [pickPair,eq]⟩
    | none =>
      have ax : a ≠ x := fun e => (List.find?_eq_none.mp eq b hb) (e ▸ h)
      simpa only [pickPair,eq] using ih ((List.mem_cons.mp ha).resolve_left ax)

end

variable {n : ℕ} {C : Type*} {p : Fin n → Part}
abbrev MapRow {n : ℕ} (p : Fin n → Part) (i : Part) := Row (Y := Fin n) p i

variable (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
  (c d : Fin n → C) (pin : Fin n → Fin n → Prop) [DecidableEq C] [DecidableRel pin]
  (f : MapRow p .fixed)

def maskList (zs : Finset (MapRow p .z)) (ls : List (MapRow p .z))
    (i : Part) : List (MapRow p i × ℕ) :=
  (sortedRows (rows G H c d pin f i)).map fun r =>
    (r, pack (zs.filter (Agree G H r)) ls)

def passes (a : MapRow p .a × ℕ) (b : MapRow p .b × ℕ) : Bool :=
  decide (Agree G H a.1 b.1 ∧ a.2 &&& b.2 ≠ 0)


theorem mem_mask (zs : Finset (MapRow p .z)) (ls : List (MapRow p .z))
    {i : Part} (a : MapRow p i × ℕ) :
    a ∈ maskList G H c d pin f zs ls i ↔
      Table G H c d pin f a.1 ∧ a.2 = pack (zs.filter (Agree G H a.1)) ls :=
  List.mem_map.trans
    ⟨fun ⟨r,hr,e⟩ =>
      have er := congrArg Prod.fst e
      have et := (mem_rows G H c d pin f r).mp ((mem_sortedRows _ _).mp hr)
      ⟨er ▸ et, (congrArg Prod.snd e).symm.trans
        (congrArg (fun v => pack (zs.filter (Agree G H v)) ls) er)⟩,
      fun ⟨t,m⟩ => ⟨a.1,(mem_sortedRows _ _).mpr ((mem_rows G H c d pin f _).mpr t),
        Prod.ext rfl m.symm⟩⟩

theorem recover_bit {α : Type*} [DecidableEq α] (A B : Finset α) (xs : List α)
    {u v : ℕ} (hu : u = pack A xs) (hv : v = pack B xs) (nz : u &&& v ≠ 0) :
    ∃ z, xs[(u &&& v).log2]? = some z ∧ z ∈ A ∧ z ∈ B :=
  let i := (u &&& v).log2
  have h : u.testBit i = true ∧ v.testBit i = true :=
    (Bool.and_eq_true _ _).mp ((Nat.testBit_and ..).symm.trans (Nat.testBit_log2 nz))
  let ⟨x,hx,ax⟩ := (bit_pack A xs i).mp ((congrArg (fun k : ℕ => k.testBit i) hu).symm.trans h.1)
  let ⟨_y,hy,by'⟩ := (bit_pack B xs i).mp ((congrArg (fun k : ℕ => k.testBit i) hv).symm.trans h.2)
  ⟨x,hx,ax,Option.some.inj (hy.symm.trans hx) ▸ by'⟩


def fourRows (a : MapRow p .a) (b : MapRow p .b) (z : MapRow p .z) :
    ∀ i, MapRow p i
  | .fixed => f
  | .a => a
  | .b => b
  | .z => z

def glue (R : ∀ i, MapRow p i) (x : Fin n) := R (p x) ⟨x,rfl⟩

def Checked (g : Fin n → Fin n) : Prop :=
  Function.Bijective g ∧ (∀ x, d (g x) = c x) ∧
  (∀ x y, pin x y → g x = y) ∧ (∀ x : {x // p x = .fixed}, g x.val = f x) ∧
  ∀ x y, H.Adj (g x) (g y) ↔ G.Adj x y

omit [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel pin] [DecidableEq C] in
theorem glue_checked (R : ∀ i, MapRow p i) (fixed : R .fixed = f)
    (fam : Family G H c d pin R) : Checked G H c d pin f (glue R) :=
  have inj : Function.Injective (glue R) :=
    fun x y => (fam.2 (p x) (p y) ⟨x,rfl⟩ ⟨y,rfl⟩).1
  have ev (k : Part) (x : {x // p x = k}) : glue R x.val = R k x :=
    by obtain ⟨x,rfl⟩ := x; rfl
  ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩,
    fun x => (fam.1 (p x)).1 ⟨x,rfl⟩, fun x => (fam.1 (p x)).2.1 ⟨x,rfl⟩,
    fun x => (ev _ x).trans (congrFun fixed x),
    fun x y => (fam.2 (p x) (p y) ⟨x,rfl⟩ ⟨y,rfl⟩).2⟩


omit [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel pin] [DecidableEq C] in
theorem glue_four (hf : Good G H c d pin f) {a : MapRow p .a}
    {b : MapRow p .b} {z : MapRow p .z} (ta : Table G H c d pin f a)
    (tb : Table G H c d pin f b) (tz : Table G H c d pin f z)
    (ab : Agree G H a b) (az : Agree G H a z) (bz : Agree G H b z) :
    Checked G H c d pin f (glue (fourRows f a b z)) :=
  glue_checked G H c d pin f (fourRows f a b z) rfl
    ⟨fun i => match i with
      | .fixed => hf
      | .a => ta.1
      | .b => tb.1
      | .z => tz.1,
    fun i j => match i,j with
      | .fixed,.fixed => hf.2.2
      | .fixed,.a => ta.2
      | .fixed,.b => tb.2
      | .fixed,.z => tz.2
      | .a,.fixed => ta.2.flip
      | .a,.a => ta.1.2.2
      | .a,.b => ab
      | .a,.z => az
      | .b,.fixed => tb.2.flip
      | .b,.a => ab.flip
      | .b,.b => tb.1.2.2
      | .b,.z => bz
      | .z,.fixed => tz.2.flip
      | .z,.a => az.flip
      | .z,.b => bz.flip
      | .z,.z => tz.1.2.2⟩


def firstPair :=
  let zs := rows G H c d pin f .z
  let ls := sortedRows zs
  pickPair (passes G H) (maskList G H c d pin f zs ls .b)
    (maskList G H c d pin f zs ls .a)

def recover : Option (Fin n → Fin n) :=
  if Good G H c d pin f then
    (firstPair G H c d pin f).bind fun ab =>
      let ls := sortedRows (rows G H c d pin f .z)
      (ls[(ab.1.2 &&& ab.2.2).log2]?).map fun z => glue (fourRows f ab.1.1 ab.2.1 z)
  else none

theorem picked_returns (hf : Good G H c d pin f)
    {a : MapRow p .a × ℕ} {b : MapRow p .b × ℕ}
    (pick : firstPair G H c d pin f = some (a,b)) :
    ∃ g, recover G H c d pin f = some g ∧ Checked G H c d pin f g :=
  let zs := rows G H c d pin f .z
  let ls := sortedRows zs
  let ⟨ma,mb,ok⟩ := pick_sound (passes G H) (maskList G H c d pin f zs ls .b)
    (as := maskList G H c d pin f zs ls .a) (a := a) (b := b) pick
  let ⟨ta,pa⟩ := (mem_mask G H c d pin f zs ls a).mp ma
  let ⟨tb,pb⟩ := (mem_mask G H c d pin f zs ls b).mp mb
  have pass : Agree G H a.1 b.1 ∧ a.2 &&& b.2 ≠ 0 := of_decide_eq_true ok
  let ⟨z,atBit,za,zb⟩ := recover_bit _ _ ls pa pb pass.2
  let ⟨mz,az⟩ := mem_filter.mp za
  have tz := (mem_rows G H c d pin f z).mp mz
  ⟨_, by simp only [recover, if_pos hf, pick, Option.bind_some]; rw [atBit]; rfl,
    glue_four G H c d pin f hf ta tb tz pass.1 az (mem_filter.mp zb).2⟩


theorem hit_returns (h : Hit G H c d pin f) :
    ∃ g, recover G H c d pin f = some g ∧ Checked G H c d pin f g :=
  let ⟨hf,a,b,ta,tb,ab,z,⟨tz,az⟩,_,bz⟩ := h
  let zs := rows G H c d pin f .z
  let ls := sortedRows zs
  let A := zs.filter (Agree G H a)
  let B := zs.filter (Agree G H b)
  have mz := (mem_rows G H c d pin f z).mpr tz
  have nz : pack A ls &&& pack B ls ≠ 0 :=
    (pack_inter A B ls (fun _ m => (mem_sortedRows _ _).mpr (mem_filter.mp m).1)).mpr
      ⟨z,mem_inter.mpr ⟨mem_filter.mpr ⟨mz,az⟩,mem_filter.mpr ⟨mz,bz⟩⟩⟩
  have ma := (mem_mask G H c d pin f zs ls (i := .a) (a,pack A ls)).mpr ⟨ta,rfl⟩
  have mb := (mem_mask G H c d pin f zs ls (i := .b) (b,pack B ls)).mpr ⟨tb,rfl⟩
  have ok : passes G H (a,pack A ls) (b,pack B ls) = true :=
    decide_eq_true ⟨ab,nz⟩
  let ⟨u,v,eq⟩ := pick_complete (passes G H) _ ma mb ok
  picked_returns G H c d pin f hf (a := u) (b := v) eq


theorem recover_sound {g : Fin n → Fin n} (r : recover G H c d pin f = some g) :
    Checked G H c d pin f g :=
  if hf : Good G H c d pin f then
    match eq : firstPair G H c d pin f with
    | none => by simp only [recover,if_pos hf,eq,Option.bind_none,reduceCtorEq] at r
    | some (a,b) =>
      let ⟨w,ew,hw⟩ := picked_returns G H c d pin f hf eq
      Option.some.inj (ew.symm.trans r) ▸ hw
  else by simp only [recover,if_neg hf,reduceCtorEq] at r

theorem recover_iff :
    (recover G H c d pin f).isSome = true ↔
      ∃ e : G ≃g H, (∀ x, d (e x) = c x) ∧ (∀ x y, pin x y → e x = y) ∧
        ∀ x : {x // p x = .fixed}, e x.val = f x :=
  ⟨fun h =>
    let ⟨g,r⟩ := Option.isSome_iff_exists.mp h
    let ⟨bij,co,pi,fx,adj⟩ := recover_sound G H c d pin f r
    ⟨⟨Equiv.ofBijective g bij, fun {x y} => adj x y⟩,co,pi,fx⟩,
   fun h =>
    let ⟨g,r,_⟩ := hit_returns G H c d pin f ((hit_iff G H c d pin f).mpr h).2
    Option.isSome_iff_exists.mpr ⟨g,r⟩⟩


/-- Specialisation without prescribed images. -/
def actualMap :=
  recover G H (degreeColor G) (degreeColor H) (fun _ _ => False) (emptyMap n)

theorem actualMap_iff : (actualMap G H).isSome = true ↔ Nonempty (G ≃g H) :=
  (recover_iff G H (degreeColor G) (degreeColor H) (fun _ _ => False) (emptyMap n)).trans
    (Iff.trans (hit_iff G H _ _ _ _).symm
      ((search_iff G H _ _ _ _).symm.trans (autoSearch_iff G H)))

theorem actualMap_sound {g : Fin n → Fin n} (h : actualMap G H = some g) :
    ∃ e : G ≃g H, ∀ x, e x = g x :=
  let ⟨bij,_,_,_,adj⟩ :=
    recover_sound G H (degreeColor G) (degreeColor H) (fun _ _ => False) (emptyMap n) h
  ⟨⟨Equiv.ofBijective g bij, fun {x y} => adj x y⟩,fun _ => rfl⟩

end P29.Three
