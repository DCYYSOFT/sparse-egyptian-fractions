import Explicit.PointCost
namespace Explicit.Design
open Real Geometry Products
noncomputable section
variable {k H p M d n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem reduced_log (m : onset H ≤ M) (t : n ∈ D.window (scale M)) (a : Label k) :
    log (D.reduced n a) ≤ 10*log (scale M) := by
  have b := D.image_upper m t a
  have u := Nat.le_of_dvd (D.positive n a) (strip_dvd D.forbidden (D.F n a))
  have g := log_le_log (Nat.cast_pos.mpr (strip_positive _ _)) ((Nat.cast_le.mpr u).trans b.le)
  rw [log_mul (Distribution.scale_pos D.large m).ne' (exp_pos _).ne',log_exp] at g
  have r : (1:ℝ) ≤ H := by exact_mod_cast D.dim_pos
  unfold reduced
  linarith [pow_le_pow_right₀ r (by decide : 6 ≤ 10),log_room D.large m,log_ten D.large m]

theorem sieve_point (m : onset H ≤ M) (t : n ∈ D.window (scale M)) :
    |D.sieveSum l (scale M) n| ≤ exp (log (scale M)/10^76) := by
  rw [D.sieve_eq]
  exact point_cost D.large l m (by simp [Label,Vertex,D.size]) (fun _ => strip_positive _ _)
    (D.reduced_log m t) (D.tail_bound l)

theorem removed_point (m : onset H ≤ M) (t : n ∈ D.window (scale M)) (e : Order k H d) :
    |D.removed l e (scale M) n| ≤ exp (log (scale M)/10^76) := by
  unfold removed
  refine point_cost D.large l m (by simp) (fun _ => strip_positive _ _)
    (fun i => D.reduced_log m t (e (.inl i))) ?_
  intro r h
  apply D.tail_bound
  intro a
  obtain ⟨i,rfl⟩ := e.surjective a
  cases i with
  | inl i => simpa using h i
  | inr i => simp
end
end Explicit.Design
