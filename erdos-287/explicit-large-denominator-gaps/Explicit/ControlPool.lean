import Explicit.MarkLimit
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
open scoped Topology
noncomputable section
variable {k H p M q B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)

def controlPool (B q : ℕ) := (D.poolAt B).filter fun x => x.val ≠ q
def controlMain (N q : ℕ) :=
  if h : q.Prime ∧ H^2 < q then D.markMain l e w.leftLine w.rightLine ⟨q,h⟩ N
  else D.pairMain l e w.leftLine w.rightLine true N

theorem control_one (B : ℕ) : D.controlPool B 1 = D.poolAt B :=
  filter_eq_self.mpr fun x _ => x.property.1.ne_one

theorem control_erase (B : ℕ) (x : Above (H^2)) :
    D.controlPool B x.val = (D.poolAt B).erase x := by
  ext y
  simp only [controlPool,mem_filter,mem_erase,and_comm,ne_eq,Subtype.val_inj]

theorem control_limit (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) :
    Tendsto (fun B => pairedMean true (D.controlPool B q)
      (D.sheet l e w.leftLine) (D.sheet l e w.rightLine) (log (scale M))⁻¹)
      atTop (𝓝 (D.controlMain l e w (scale M) q)) := by
  by_cases a : q = 1
  · subst q
    simp only [D.control_one,controlMain,Nat.not_prime_one,false_and,dite_false]
    exact D.attached_limit l e m _ _ (by simp) true
  obtain ⟨b,h,_⟩ := w.mark_scale D m c (e (.inr 0)) u a
  have f := And.intro b (D.forbidden_large b h)
  have g (B : ℕ) : D.controlPool B q = (D.poolAt B).erase ⟨q,f⟩ :=
    D.control_erase B ⟨q,f⟩
  simp only [g,controlMain,dite_eq_left f]
  exact D.mark_limit l e _ _ ⟨q,f⟩ m h
end
end Explicit.Design
