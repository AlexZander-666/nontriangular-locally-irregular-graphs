import Pruning41
import Scan

namespace P29.Profiles.G41
open Irregular29 Finset
variable {n h t : ℕ}

/-- The first components are u₂ and u₃. The last three are u₄, s_(h+1), s_(h+2). -/
abbrev Digits := ℕ × ℕ × ℕ × ℕ × ℕ
def digits (c : Short h) : Digits :=
  (c.1.val,c.2.1.val,c.2.2.1.val,c.2.2.2.1.val,c.2.2.2.2.val)

def readDigits (s : Fin n → ℕ) (h : ℕ) : Digits :=
  let x := lv (extend s) (h-2)
  (x.b.toNat,(x.u 0).toNat,(x.u 1).toNat,
    (extend s (h+1)).toNat,(extend s (h+2)).toNat)

def baseline (h t : ℕ) : ℤ :=
  (∑ i ∈ range h, (i : ℤ) * (i - (1 : ℤ))) + ((h : ℤ)-1)*t

def amount (h t : ℕ) := Scan.answer h t (baseline h t)

theorem amount_eq (p : Params n h t) : amount h t = P29.target h t :=
  Scan.answer_eq (by exact_mod_cast p.pos) (by exact_mod_cast p.lt)

def tail (c : Short h) (i : ℕ) : ℤ :=
  if i = 0 then c.2.1.val else if i = 1 then c.2.2.1.val else 0

/-- A signed reconstruction. Invalid digits cannot alias a valid row through toNat. -/
def firstPart (h t : ℕ) (a : ℤ) (c : Short h) : ℤ :=
  2*a - baseline h t - c.2.2.2.1.val - 2*(c.2.2.2.2.val : ℤ)
    - 2*(c.1.val : ℤ) - accum (h-2) (fun i => (i+3 : ℤ)*tail c i)

def unpack (n h t : ℕ) (a : ℤ) (c : Short h) : Fin n → ℕ :=
  let u := firstPart h t a c
  let center := (t : ℤ) + u + c.1.val + accum (h-2) (tail c)
    - c.2.2.2.1.val - c.2.2.2.2.val
  fun i =>
    let j := label i
    if j < h-2 then ((j : ℤ) - tail c (h-2-1-j)).toNat
    else if j = h-2 then j - c.1.val
    else if j = h-1 then ((j : ℤ) - u).toNat
    else if j = h then center.toNat
    else if j = h+1 then c.2.2.2.1.val
    else if j = h+2 then c.2.2.2.2.val
    else 0

theorem tail_eq (s : Profile n h t) : tail (shortCode s) = (low s).u := by
  funext i
  have := tail_small s i
  simp only [tail,shortCode]
  split_ifs <;> subst_vars <;> omega

theorem parts_eq (s : Profile n h t) :
    firstPart h t (P29.target h t) (shortCode s) = (low s).a := by
  have he : Irregular29.weight (h-2) (low s) + excessOf s =
        Scalar.minimum h t + Scalar.slack h t (base h t) := s.property.test.2.2.1
  have hb := capacity_ext s (h-2)
  have hp := capacity_ext s (h+1)
  have hq := capacity_ext s (h+2)
  have hv := (high_shape s).2.1
  unfold firstPart
  rw [tail_eq]
  simp only [shortCode,Irregular29.weight,Scalar.slack,P29.target,low,lv,baseline,base] at he ⊢
  omega

theorem roundtrip (p : Params n h t) (s : Profile n h t) :
    unpack n h t (amount h t) (shortCode s) = s.val := by
  have hh := p.height
  funext i
  unfold unpack
  rw [amount_eq p,parts_eq,tail_eq]
  have center : extend s.val h =
      (t : ℤ) + (low s).a + (low s).b + accum (h-2) (low s).u -
        extend s.val (h+1) - extend s.val (h+2) := by
    have hr := s.property.test.2.2.2.1.1
    simp only [Rows,uv,low] at hr ⊢
    omega
  have ha := extend_at s.val i
  have hb := capacity_ext s (h-2)
  have hp := capacity_ext s (h+1)
  have hq := capacity_ext s (h+2)
  have hc : h-2+1 = h-1 := by omega
  simp only [shortCode,low,lv,hc] at center ⊢
  split_ifs
  · rw [show h-2-1-(h-2-1-label i) = label i by omega]; omega
  · rename_i _ eq; rw [eq] at ha; omega
  · rename_i _ _ eq; rw [eq] at ha; omega
  · rename_i _ _ _ eq; rw [eq] at ha; omega
  · rename_i _ _ _ _ eq; rw [eq] at ha; omega
  · rename_i _ _ _ _ _ eq; rw [eq] at ha; omega
  · have hi : label i ≤ n := i.isLt
    have hz : extend s.val (h+(label i-(h+3)+3)) = 0 :=
      s.property.test.2.2.2.1.2 _ (by omega)
    rw [show h+(label i-(h+3)+3) = label i by omega] at hz
    omega

def numeric (s : Fin n → ℕ) (h t : ℕ) (a : ℤ) : Prop :=
  (∀ i, s i ≤ label i) ∧ (∑ i, s i) = n ∧ (∑ i, (s i : ℤ) * i.val) = 2*a ∧
  let k := h-2
  let f := extend s
  let x := lv f k
  let y := uv f h
  let v := Irregular29.weight n y
  let z := cut h t k x
  let X := (t : ℤ)+x.a+x.b+accum k x.u
  v ≤ z ∧ (z-v)%2 = 0 ∧
  Irregular29.weight k x + v = 2*a-baseline h t ∧
  (Rows X (f h) v y ∧ ∀ i, i < n → y.u i = 0) ∧
  (∀ i, i < k → 0 < x.u i → (i : ℤ)+3+v ≤ 4 ∧
    (i ≠ 0 → i = 1 ∧ v = 0 ∧ x.u i = 1)) ∧
  (v = 2 → x.a = Irregular29.weight k x ∧ x.b = 0 ∧ ∀ i, i < k → x.u i = 0)

instance decNumeric (s : Fin n → ℕ) (h t : ℕ) (a : ℤ) :
    Decidable (numeric s h t a) := by
  unfold numeric Rows
  dsimp only
  apply instDecidableAnd

theorem numeric_iff (p : Params n h t) (s : Fin n → ℕ) :
    numeric s h t (amount h t) ↔ Good h t s := by
  have e : Scalar.minimum h t + Scalar.slack h t (base h t) =
      2 * P29.target h t - baseline h t := by unfold Scalar.slack P29.target baseline base; omega
  rw [amount_eq p]
  unfold numeric
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,b,c,?_⟩
    unfold tests
    rw [e]
    exact d
  · intro z
    have d := z.test
    unfold tests at d
    rw [e] at d
    exact ⟨z.capacity,z.mass,z.vol,d⟩

def accepted (n h t : ℕ) (a : ℤ) (c : Short h) : Bool :=
  let s := unpack n h t a c
  decide (readDigits s h = digits c ∧ numeric s h t a)

/-- Only the five digits survive filtering. The scalar calculation is shared. -/
def generate (n h t : ℕ) : Finset (Short h) :=
  let a := amount h t
  univ.filter (fun c => accepted n h t a c)

theorem mem_generate (p : Params n h t) (c : Short h) :
    c ∈ generate n h t ↔ ∃ s : Profile n h t, shortCode s = c := by
  simp only [generate,mem_filter,mem_univ,true_and]
  simp only [accepted,decide_eq_true_eq,numeric_iff p]
  constructor
  · rintro ⟨e,ok⟩
    refine ⟨⟨_,ok⟩,?_⟩
    rcases c with ⟨x,y,z,u,v⟩
    simp only [readDigits,digits,Prod.mk.injEq] at e
    simpa only [shortCode,low,Prod.mk.injEq,Fin.ext_iff] using e
  · rintro ⟨s,rfl⟩
    rw [roundtrip p]
    exact ⟨rfl,s.property⟩

theorem exact_list (p : Params n h t) :
    ∀ s : Fin n → ℕ, Good h t s ↔
      ∃! c : Short h, c ∈ generate n h t ∧ unpack n h t (amount h t) c = s := by
  intro s
  constructor
  · intro hs
    let w : Profile n h t := ⟨s,hs⟩
    refine ⟨shortCode w,⟨(mem_generate p _).mpr ⟨w,rfl⟩,roundtrip p w⟩,?_⟩
    rintro c ⟨hc,eq⟩
    obtain ⟨z,rfl⟩ := (mem_generate p c).mp hc
    rw [roundtrip p] at eq
    exact congrArg shortCode (show z = w from Subtype.ext eq)
  · rintro ⟨c,⟨hc,rfl⟩,_⟩
    obtain ⟨z,rfl⟩ := (mem_generate p c).mp hc
    rw [roundtrip p]
    exact z.property

theorem candidates (h : ℕ) :
    (univ : Finset (Short h)).card = 12*(h+1)^2 := by
  simp only [card_univ,Short,Fintype.card_prod,Fintype.card_fin]
  ring

theorem calls (n h t : ℕ) :
    (generate n h t).card ≤ 12*(h+1)^2 :=
  (card_filter_le _ _).trans_eq (candidates h)

end P29.Profiles.G41

namespace P29.Profiles.G41

def slots (h : ℕ) : List (Short h) :=
  (List.finRange (h+1)) ×ˢ ((List.finRange (h+1)) ×ˢ
    ((List.finRange 2) ×ˢ ((List.finRange 3) ×ˢ (List.finRange 2))))

def emit (n h t : ℕ) : List (Short h) :=
  let a := amount h t
  (slots h).filter (accepted n h t a)

theorem slots_length (h : ℕ) : (slots h).length = 12*(h+1)^2 := by
  simp only [slots,List.length_product,List.length_finRange]
  ring

theorem slots_nodup (h : ℕ) : (slots h).Nodup := by
  unfold slots
  repeat' first | apply List.Nodup.product | apply List.nodup_finRange

theorem emit_nodup (n h t : ℕ) : (emit n h t).Nodup :=
  (slots_nodup h).filter _

theorem emit_spec {n h t : ℕ} (p : Params n h t) (c : Short h) :
    c ∈ emit n h t ↔ ∃ s : Profile n h t, shortCode s = c := by
  rw [← mem_generate p]
  rcases c with ⟨x,y,z,u,v⟩
  simp [generate,emit,slots,List.mem_product]

end P29.Profiles.G41

namespace P29.Profiles.G41
open Finset
def tri (k : ℕ) := ∑ j ∈ range k, j
def height (n : ℕ) := ((range (n+1)).filter (fun k => tri k < n)).sup id
def fromOrder (n : ℕ) : List Digits :=
  let h := height n
  (emit n h (n - tri h)).map digits

theorem step (h : ℕ) : tri (h+1) = tri h + h := sum_range_succ _ _
theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ (fun i => by rw [step]; omega)

theorem height_eq {n h t : ℕ} (p : Params n h t) : height n = h ∧ n - tri h = t := by
  have hc : n = tri h + t := p.card
  have ht := p.pos
  have hl := p.lt
  have hh := p.height
  constructor
  · apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      have := (mem_filter.mp hk).2
      change k ≤ h
      by_contra! hn
      have lo := tri_mono (show h+1 ≤ k by omega)
      rw [step] at lo
      omega
    · have e := step (h-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at e
      exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
  · omega

theorem on_domain (n : ℕ) (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, Params n h t ∧ (emit n h t).Nodup ∧
      fromOrder n = (emit n h t).map digits ∧
      ∀ s : Fin n → ℕ, Good h t s ↔
        ∃! c : Short h, c ∈ emit n h t ∧ unpack n h t (amount h t) c = s := by
  obtain ⟨h,t,p⟩ := params_exist hn nt
  refine ⟨h,t,p,emit_nodup _ _ _,?_,?_⟩
  · unfold fromOrder
    rw [(height_eq p).1]
    dsimp only
    rw [(height_eq p).2]
  · intro s
    simp only [exact_list p,emit_spec p,mem_generate p]

end P29.Profiles.G41
