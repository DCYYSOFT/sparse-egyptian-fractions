import Explicit.AgainstExpand
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution
noncomputable section
variable {k H p M B q : ℕ} (D : Design k H p) (e : Order k H 2) (w : ShortChoice)
def ControlAP (a : Label k) (N : ℕ) (G : ℕ → ℝ) (X : ℝ) (E : ℕ → ℝ) :=
  ∀ n ∈ controlLevels N, ∀ r : ℕ, r.Coprime (D.baseMod a*n) →
    p.Coprime (D.baseMod a*n) → Squarefree n → (D.baseMod a).Coprime n →
    |along (D.endpoint a N D.start) (D.endpoint a N D.stop) (D.baseMod a*n) r G -
      X/n.totient| ≤ E n

set_option maxHeartbeats 500000 in
theorem control_ap_error (m : onset H ≤ M) (c : Clear (scale M) p)
    {G : ℕ → ℝ} {X : ℝ} {E : ℕ → ℝ} (t : D.ControlAP (e (.inr 0)) (scale M) G X E)
    (i : q ∈ w.markSet (scale M)) (f : D.Assign B q)
    (y : D.controlJoint f*q ∈ controlLevels (scale M)) :
    |(∑ n ∈ D.controlEvent e f (scale M), G (D.F n (e (.inr 0)))) -
      X/q.totient/(D.controlJoint f).totient| ≤ E (D.controlJoint f*q) := by
  obtain ⟨u,v⟩ := D.mark_valid w m c (e (.inr 0)) i
  obtain ⟨r,s,g⟩ := D.control_along e f u v (scale M) G
  have a := D.control_coprime f u
  have b := (D.control_free f).mul_left v
  have j : (D.baseMod (e (.inr 0))).Coprime (D.controlJoint f*q) :=
    (D.slope_ext (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) b) _).symm
  have z := (D.slope_ext D.coprime (e (.inr 0))).mul_right
    (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) b.symm)
  have d : Squarefree q := u.elim (fun h => h.symm ▸ squarefree_one) (fun b => b.squarefree)
  have k := t _ y r s z ((Nat.squarefree_mul a).mpr ⟨D.control_squarefree f,d⟩) j
  rw [Nat.totient_mul a,Nat.cast_mul,mul_comm _ (q.totient:ℝ),← div_div] at k
  rw [g]
  exact k
end
end Explicit.Design
