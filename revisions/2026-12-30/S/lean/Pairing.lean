import Stabilize

/-! Joint refinement and the two remaining vertices in §4. -/
namespace P29.Three
open scoped Classical
open SimpleGraph
noncomputable section

variable {X Y C : Type*} {c : X → C} {d : Y → C}

/-- A vertex in a colour that is not a singleton. -/
def Unmatched (c : X → C) (x : X) : Prop := ∃ y, y ≠ x ∧ c y = c x

/-- No third vertex belongs to any nonsingleton colour. -/
def TwoLeft (c : X → C) (a b : X) : Prop :=
  a ≠ b ∧ c a = c b ∧ ∀ x, Unmatched c x → x = a ∨ x = b

/-- Excluding x itself leaves at most y of this colour. -/
def Narrow (c : X → C) (x y : X) : Prop :=
  ∀ z, c z = c y → z ≠ x → z = y

theorem narrow_of_two {a b x y : X} (h : TwoLeft c a b) (ne : x ≠ y) :
    Narrow c x y ∨ Narrow c y x :=
  if hy : Unmatched c y then
    if hx : Unmatched c x then
      Or.inl fun z hz zx => Classical.byContradiction fun zy =>
        have cover := h.2.2 z ⟨y, Ne.symm zy, hz.symm⟩
        have cx := h.2.2 x hx
        have cy := h.2.2 y hy
        by grind
    else Or.inr fun z hz _ => Classical.byContradiction fun zx => hx ⟨z, zx, hz⟩
  else Or.inl fun z hz _ => Classical.byContradiction fun zy => hy ⟨z, zy, hz⟩

theorem narrow_map {x y : X} (e : X ≃ Y) (col : ∀ v, d (e v) = c v)
    (h : Narrow c x y) : Narrow d (e x) (e y) :=
  fun z hz zx =>
    have he := e.apply_symm_apply z
    have hc := (col (e.symm z)).symm.trans ((congrArg d he).trans (hz.trans (col y)))
    he.symm.trans (congrArg e (h _ hc (fun eq => zx (he.symm.trans (congrArg e eq)))))

variable [Fintype X] [Fintype Y] {G : SimpleGraph X} {H : SimpleGraph Y}

theorem count_pos (P : X → Prop) : Nonempty {z // P z} ↔ 0 < count P :=
  Fintype.card_pos_iff.symm

theorem detect_edge {x y : X} (h : Narrow c x y) :
    G.Adj x y ↔ 0 < (refineColor G c x).2 (c y) :=
  Iff.trans
    (show G.Adj x y ↔ Nonempty {z // G.Adj x z ∧ c z = c y} from
      ⟨fun a => ⟨⟨y, a, rfl⟩⟩, fun ⟨⟨z, a, hz⟩⟩ => (h z hz a.ne.symm) ▸ a⟩)
    (count_pos _)

/-- Both maps and nonedges are controlled by the same neighbour records. -/
theorem records_adj (e : X ≃ Y) (col : ∀ v, d (e v) = c v)
    (recEq : ∀ x, refineColor H d (e x) = refineColor G c x)
    {x y : X} (h : Narrow c x y) : H.Adj (e x) (e y) ↔ G.Adj x y :=
  (detect_edge (G := H) (narrow_map e col h)).trans <|
    (iff_of_eq (congrArg (fun k : ℕ => 0 < k)
      (congrArg₂ (fun (r : C × (C → ℕ)) (k : C) => r.2 k) (recEq x) (col y)))).trans
      (detect_edge h).symm

theorem pair_adj {a b : X} (h : TwoLeft c a b)
    (e : X ≃ Y) (col : ∀ v, d (e v) = c v)
    (recEq : ∀ x, refineColor H d (e x) = refineColor G c x)
    (x y : X) : H.Adj (e x) (e y) ↔ G.Adj x y :=
  if ne : x ≠ y then
    (narrow_of_two h ne).elim (records_adj e col recEq)
      (fun hy => ⟨fun adj => ((records_adj e col recEq hy).mp adj.symm).symm,
        fun adj => ((records_adj e col recEq hy).mpr adj.symm).symm⟩)
  else ⟨fun adj => False.elim (ne (fun eq => adj.ne (congrArg e eq))),
        fun adj => False.elim (ne adj.ne)⟩

variable {n : ℕ}

theorem stable_pair_adj (st : Stable G H c d n) {a b : X}
    (h : TwoLeft (iterate G c n) a b)
    (e : X ≃ Y) (col : ∀ v, iterate H d n (e v) = iterate G c n v)
    (x y : X) : H.Adj (e x) (e y) ↔ G.Adj x y :=
  pair_adj h e col (fun v => (st (.inr (e v)) (.inl v)).mp (col v)) x y

theorem initial_color {x : X} {y : Y} (k : ℕ)
    (eq : iterate H d k y = iterate G c k x) : d y = c x := by
  induction k with
  | zero => exact eq
  | succ k ih => exact ih (congrArg (forget k) eq)

/-- Prescriptions have been assigned private colours on the target side. -/
def PrivatePins (c : X → C) (d : Y → C) (pin : X → Y → Prop) : Prop :=
  ∀ x y, pin x y → ∀ z, d z = c x → z = y

/-- Every colour matching, with its actual underlying function unchanged. -/
theorem either_pairing (st : Stable G H c d n) {a b : X}
    (h : TwoLeft (iterate G c n) a b)
    {pin : X → Y → Prop} (hp : PrivatePins c d pin)
    (e : X ≃ Y) (col : ∀ v, iterate H d n (e v) = iterate G c n v) :
    ∃ f : G ≃g H, f.toEquiv = e ∧ (∀ x, d (f x) = c x) ∧
      ∀ x y, pin x y → f x = y :=
  have base : ∀ x, d (e x) = c x := fun x => initial_color n (col x)
  ⟨⟨e, fun {x y} => stable_pair_adj st h e col x y⟩, rfl, base,
    fun x y p => hp x y p _ (base x)⟩

theorem match_sizes (hist : sizes c = sizes d) :
    ∃ e : X ≃ Y, ∀ x, d (e x) = c x :=
  let F (k : C) : {x // c x = k} ≃ {y // d y = k} :=
    Fintype.equivOfCardEq (congrFun hist k)
  ⟨(Equiv.sigmaFiberEquiv c).symm.trans
      ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv d)),
    fun x => (F (c x) ⟨x,rfl⟩).property⟩

/-- Under the two-left hypothesis the multiplicity test alone is complete.
The subsequent direct edge check is consequently safe. -/
theorem two_left_iff (st : Stable G H c d n) {a b : X}
    (h : TwoLeft (iterate G c n) a b)
    {pin : X → Y → Prop} (hp : PrivatePins c d pin) :
    Witness G H c d pin ↔ sizes (iterate G c n) = sizes (iterate H d n) :=
  ⟨fun w => same_sizes G H _ _ pin ((iterate_iff G H c d pin n).mpr w),
   fun hist =>
    let ⟨e,col⟩ := match_sizes hist
    let ⟨f,_,base,req⟩ := either_pairing st h hp e col
    ⟨f,base,req⟩⟩

omit [Fintype X] [Fintype Y] in
theorem swap_color {a b : X} (ab : c a = c b) (e : X ≃ Y)
    (col : ∀ v, d (e v) = c v) (v : X) :
    d (((Equiv.swap a b).trans e) v) = c v :=
  (col _).trans (by simp only [Equiv.swap_apply_def]; split_ifs <;> grind)

theorem both_pairings (st : Stable G H c d n) {a b : X}
    (h : TwoLeft (iterate G c n) a b)
    {pin : X → Y → Prop} (hp : PrivatePins c d pin)
    (hist : sizes (iterate G c n) = sizes (iterate H d n)) :
    ∃ f g : G ≃g H, f a ≠ g a ∧ f a = g b ∧ f b = g a ∧
      (∀ x, x ≠ a → x ≠ b → f x = g x) ∧
      (∀ x, d (f x) = c x ∧ d (g x) = c x) ∧
      ∀ x y, pin x y → f x = y ∧ g x = y :=
  let ⟨e,col⟩ := match_sizes hist
  let ⟨f,hf,cf,pf⟩ := either_pairing st h hp e col
  let ⟨g,hg,cg,pg⟩ := either_pairing st h hp _ (swap_color h.2.1 e col)
  have ef (x : X) : f x = e x := DFunLike.congr_fun hf x
  have eg (x : X) : g x = e (Equiv.swap a b x) := DFunLike.congr_fun hg x
  have ga := (eg a).trans (congrArg e (Equiv.swap_apply_left a b))
  have gb := (eg b).trans (congrArg e (Equiv.swap_apply_right a b))
  ⟨f, g, fun eq => h.1 (e.injective ((ef a).symm.trans (eq.trans ga))),
    (ef a).trans gb.symm, (ef b).trans ga.symm,
    fun x xa xb => (ef x).trans
      ((congrArg e (Equiv.swap_apply_of_ne_of_ne xa xb)).symm.trans (eg x).symm),
    fun x => ⟨cf x,cg x⟩, fun x y p => ⟨pf x y p, pg x y p⟩⟩

end
end P29.Three
