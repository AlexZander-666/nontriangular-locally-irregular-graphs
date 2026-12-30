import Main29
import Masked
open SimpleGraph P29.Orbits
open scoped Classical
namespace P29.Profiles
/-- Independently spell out the domain and the unlabelled quotient used by the claim. -/
def Original : Prop := ∀ (n : ℕ) (_hn : 3 ≤ n) (_nt : ∀ k : ℕ, n ≠ k*(k+1)/2),
    ∃ h t, ∃ p : Params n h t,
    (∀ G : SimpleGraph (Fin n),
      ((∀ x y, G.Adj x y → G.degree x ≠ G.degree y) ∧
       ∀ F : SimpleGraph (Fin n), (∀ x y, F.Adj x y → F.degree x ≠ F.degree y) →
         F.edgeFinset.card ≤ G.edgeFinset.card) ↔
      ∃ s : Profile n h t, ∃ i : Fin (L s.val), Nonempty ((build p s i).val ≃g G)) ∧
    (∀ G H : SimpleGraph (Fin n), ∀ [_a : DecidableRel G.Adj] [_b : DecidableRel H.Adj],
      Three.bitSearch G H = true ↔ Nonempty (G ≃g H)) ∧
    Nat.card (Quotient (rel n)) =
      ∑ s : Profile n h t, partitionSum
        (fun i : Active s.val (need s.val) => s.val i.val)
        (fun i => label i.val - s.val i.val)

theorem solveOriginal : Original := by
  intro n hn nt
  obtain ⟨h,t,p,_,_,_,_,hc,_,_,he⟩ := classification hn nt
  exact ⟨h,t,p,hc,fun G H a b => @Three.bitSearch_iff n G H a b,he⟩
end P29.Profiles
