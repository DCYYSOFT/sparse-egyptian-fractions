import Explicit.PathConfig
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open scoped Classical
noncomputable section
variable {k H p q B N T n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i j : Fin 2)

theorem path_isolated (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (d : q ∣ D.F n (e (.inr i))) (b : ∀ a, D.F n a ≤ B) :
    isolated (LargeGaps.off e (D.reduced n)) (D.controlPool B q) := by
  rcases v with rfl|t
  · rw [D.control_one]; exact D.off_isolated e b
  have a := t.coprime_iff_not_dvd.mp u
  let r : Above (H^2) := ⟨q,t,lt_of_not_ge fun y => a (Q_small t y)⟩
  rw [show D.controlPool B q = (D.poolAt B).erase r from D.control_erase B r]
  obtain ⟨h,g,z⟩ := D.forced_isolated e i r b d a
  have eq (x) : D.forcedPull e i r.val n (.inl x) = LargeGaps.off e (D.reduced n) x := rfl
  refine ⟨fun x => ?_,fun x => ?_,fun y x j m k => ?_⟩
  · rw [← eq];exact h _
  · rw [← eq];exact g _
  · rw [← eq] at m k
    exact Sum.inl.inj (z y _ _ m k)

def pathWeight (N : ℕ) (f : D.PathIndex B q) :=
  twin (D.controlPool B q) (D.sectionAt l e) (D.sectionAt l e) N f

def FourWeights.matchesAt (w : FourWeights N) (V : ℕ → ℝ) (q n : ℕ) :=
  divisorSum (longTop N) w.u (D.F n (e (.inr j))) * divisorSum (longTop N) w.v (D.F n (e (.inr j))) *
    (divisorSum (longTop N) (restrictQ q w.s) (D.F n (e (.inr i))) *
    divisorSum (longTop N) (restrictQ q w.t) (D.F n (e (.inr i)))) = (V n:ℂ)
end
end Explicit.Design
