import Envelope41

namespace P29.G41
open Profiles
variable {x y h t n d i j : ℕ}

def scale (h : ℕ) := 2^(W (h+3)*(M h + 2))

theorem ga (hd : 2 ≤ d) (a : x ≤ d^i) (b : y ≤ d^j) :
    x+y ≤ d^(max i j+1) := by
  have ax := a.trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have by' := b.trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add ax by').trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hd)

theorem gm (a : x ≤ d^i) (b : y ≤ d^j) : x*y ≤ d^(i+j) :=
  (Nat.mul_le_mul a b).trans_eq (pow_add d i j).symm

theorem gp (a : x ≤ d) (k : ℕ) : x^k ≤ d^k := Nat.pow_le_pow_left a k

theorem gw (hd : 0 < d) (a : x ≤ d) : W x ≤ d :=
  width hd (a.trans_lt Nat.lt_two_pow_self)

theorem scale_base (p : Params n h t) :
    12 ≤ scale h ∧ n+M h+3 ≤ scale h ∧ R h ≤ scale h ∧
      S h ≤ scale h ∧ 2^M h ≤ scale h := by
  have hh := p.height
  have hu := upper_n p
  have hm : 4 ≤ M h + 2 := by unfold M; omega
  have strong : (h+3)^4 ≤ scale h := by
    unfold scale
    rw [pow_mul]
    exact (gp (fits _).le _).trans (Nat.pow_le_pow_right (by positivity) hm)
  have low : 12*(h+3)^2 ≤ scale h := by
    refine le_trans ?_ strong
    rw [show 4 = 2+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have se := (address_width h).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left (W (h+3)) (Nat.le_add_right (M h) 2)))
  have wb : M h ≤ W (h+3)*(M h+2) :=
    (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by unfold W; omega))
  refine ⟨by nlinarith,?_,?_,se,Nat.pow_le_pow_right (by decide) wb⟩
  · unfold M; nlinarith
  · unfold R; exact (Nat.mul_le_mul_left _ (gp (by omega : h+1 ≤ h+3) 2)).trans low

theorem uniform (p : Params n h t) :
    arithmetic n h t ≤ 2^(W (h+3)*(M h+2)*16) ∧
    bitTime n h t ≤ 2^(W (h+3)*(M h+2)*40) := by
  obtain ⟨lo,a,b,c,e⟩ := scale_base p
  let D := scale h
  have hd : 2 ≤ D := by unfold D; omega
  have pos : 0 < D := by omega
  have hm : h+3 ≤ M h := by unfold M; omega
  have unit {x : ℕ} (l : x ≤ D) : x ≤ D^1 := by rwa [pow_one]
  change n+M h+3 ≤ D at a
  have nn := unit (by omega : n+1 ≤ D)
  have mm := unit (by omega : M h ≤ D)
  have m2 := gp (by omega : M h ≤ D) 2
  have r := unit b
  have s := unit c
  have one := unit (by omega : 1 ≤ D)
  have two := unit hd
  have three := unit (by omega : 3 ≤ D)
  have ten := unit (by unfold D; omega : 10 ≤ D)
  have typ := ga hd (ga hd s (gm two (gm s (gm two m2)))) two
  have g := gm r (ga hd (gm (unit e) typ) two)
  have idx := gm r (ga hd (gm (ga hd m2 one) s) (gm (gm m2 s) two))
  have pre := ga hd (ga hd (gp (by omega : n+1 ≤ D) 2)
      (gp (by omega : h+1 ≤ D) 2)) (gm r nn)
  have full := ga hd (ga hd pre g) idx
  have ar := gm full (gp a 4)
  have base := ga hd (ga hd (ga hd (unit (gw pos b))
    (gm (unit (gw pos (by omega : n ≤ D))) (unit (by omega : n ≤ D)))) m2) one
  have pit := ga hd (ga hd (ga hd base (gm (unit (gw pos (by omega : h+3 ≤ D))) mm)) m2) one
  have cap := ga hd pit (gm ten (unit (gw pos a)))
  have bt := gm ar (ga hd (ga hd (gm cap cap) (gm three cap)) one)
  rw [pow_mul 2 _ 16,pow_mul 2 _ 40]
  refine ⟨(whole p).1.trans (ar.trans (Nat.pow_le_pow_right pos (by decide))),?_⟩
  have hb := (whole p).2
  rw [pow_two (capacity n h)] at hb
  exact hb.trans (bt.trans (Nat.pow_le_pow_right pos (by decide)))

theorem join_uniform {m' : ℕ} (le : m' ≤ M h) : (T3 h m')^3 ≤ scale h :=
  (join_exponent le).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (width (by unfold W; omega)
      ((Nat.le_succ _).trans_lt (fits _)))))

end P29.G41

namespace P29.G41
open Profiles Profiles.G41

/-- Original domain. Short enumeration, equality with the ordinary count,
output widths, scalar and bit budgets and join size at all residual orders. -/
theorem original_domain (n : ℕ) (hn : 3 ≤ n) (nt : NonTri n) :
    ∃ h t, Params n h t ∧ h = height n ∧ t = n - tri h ∧
      (fromOrder n).Nodup ∧ (fromOrder n).length * (2*W h + 4) ≤ R h * (2*W h+4) ∧
      (total n h t).1 = N n ∧ W (Nat.card (Opt n)) ≤ B n h ∧ W (N n) ≤ B n h ∧
      arithmetic n h t ≤ 2^(W (h+3)*(M h+2)*16) ∧
      bitTime n h t ≤ 2^(W (h+3)*(M h+2)*40) ∧
      ∀ m' ≤ M h, (T3 h m')^3 ≤ scale h := by
  obtain ⟨h,t,p⟩ := params_exist hn nt
  exact ⟨h,t,p,(height_eq p).1.symm,(height_eq p).2.symm,
    (code_image p).1,short_storage p,exact_total p,(outputs p).1,(outputs p).2,
    (uniform p).1,(uniform p).2,fun _ hm => join_uniform hm⟩

end P29.G41
