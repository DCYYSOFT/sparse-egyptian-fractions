import Explicit.ControlAlong
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p B q : ℕ} (D : Design k H p) (e : Order k H 2)

def restrictMap (j : ControlIndex H) : Fin (H-2) ⊕ Fin 2 := Sum.map id (fun _ => 1) j
theorem restrict_inj : Function.Injective (restrictMap (H := H)) := by
  rintro (x|x) (y|y) h <;> simp [restrictMap] at h ⊢
  · exact h
  exact Subsingleton.elim _ _

def controlPull (q n : ℕ) (j : ControlIndex H) := D.forcedPull e 1 q n (restrictMap j)
theorem control_pull_one (n : ℕ) : D.controlPull e 1 n = D.pulled (controlMap e) n := by
  funext j
  unfold controlPull forcedPull
  split
  · unfold pulled reduced
    rw [strip,permitted,strip_factors,filter_eq_self.mpr]
    · rfl
    exact fun r t => (Nat.prime_of_mem_primeFactors (mem_filter.mp t).1).not_dvd_one
  rfl

theorem control_isolated {n : ℕ} (v : ∀ a, D.F n a ≤ B) (a : q = 1 ∨ q.Prime)
    (d : q ∣ D.F n (e (.inr 1))) (b : q.Coprime D.forbidden) :
    isolated (D.controlPull e q n) (D.controlPool B q) := by
  rcases a with rfl|t
  · rw [D.control_one,D.control_pull_one]
    exact D.pulled_isolated _ (control_inj e) v
  have g := t.coprime_iff_not_dvd.mp b
  let x : Above (H^2) := ⟨q,t,D.forbidden_large t g⟩
  have eq : D.controlPool B q = (D.poolAt B).erase x := D.control_erase B x
  rw [eq]
  obtain ⟨j,r,h⟩ := D.forced_isolated e 1 x v d (fun u => g (dvd_mul_of_dvd_right u p))
  exact ⟨fun i => j (restrictMap i),fun i => r (restrictMap i),
    fun y i l m z => restrict_inj (h y _ _ m z)⟩

theorem control_hits (n : ℕ) (a : q = 1 ∨ q.Prime) (f : D.Assign B q) :
    hits (D.controlPull e q n) (D.controlPool B q) f ↔
      hits (D.pulled (controlMap e) n) (D.controlPool B q) f := by
  rcases a with rfl|t
  · rw [D.control_pull_one]
  unfold hits occurs
  refine forall_congr' fun x => forall_congr' fun j => forall_congr' fun _ => imp_congr_right fun _ => ?_
  have z : ¬underlying _ x ∣ q := fun s =>
    (mem_filter.mp x.property).2 ((Nat.prime_dvd_prime_iff_eq (underlying_prime _ x) t).mp s)
  unfold controlPull forcedPull
  split
  · exact strip_prime (strip_positive _ _).ne' (underlying_prime _ x) z
  · rfl
end
end Explicit.Design
