import Explicit.MovedBound
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Filter
open scoped Topology
noncomputable section
variable {k H p N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))

theorem forced_limit (a : ¬q.val ∣ D.modulus) (h : 1 < N)
    (r : radius R ≤ 1) (A : (Fin (H-2) ⊕ Fin 2 → ℝ) → ℝ)
    (g : ∀ n, q.val ∣ D.F n (e (.inr i)) →
      LargeGaps.sieveSum (D.forcedPull e i q.val n) A (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled e n) (D.sheet l e R) (log N)⁻¹)
    (b : ∀ x, (∀ j, 0 ≤ x j) → |A x| ≤ 1) (c : narrow A (radius R))
    {V : ℝ} (t : Tendsto (fun B => signedMean false ((D.poolAt B).erase q) A (log N)⁻¹)
      atTop (𝓝 V)) :
    |D.forcedSum l e R i N q.val - D.width*N/D.modulus/q.val * V| ≤
      2*((N:ℝ)^(radius R+radius R)*(1+log N)^(2*H)) := by
  apply le_of_tendsto (tendsto_const_nhds.sub (tendsto_const_nhds.mul t)).abs
  filter_upwards [eventually_ge_atTop (D.ceiling N)] with B v
  have y := two_total ((D.poolAt B).erase q) A A b b c c r r h
  have z : Fintype.card (Fin (H-2) ⊕ Fin 2) = H := by have := D.large; simp;omega
  rw [z] at y
  exact (D.forced_round l e R i q a v A g).trans (mul_le_mul_of_nonneg_left y (by norm_num))

theorem moved_limit (a : ¬q.val ∣ D.forbidden) (h : 1 < N)
    (r : radius R ≤ 1) (v : 0 ≤ coord N q.val) :
    |D.forcedSum l e R i N q.val - D.width*N/D.modulus/q.val *
      D.movedMain l e R i q N v| ≤ 2*((N:ℝ)^(radius R+radius R)*(1+log N)^(2*H)) := by
  have u : 0 < log N := log_pos (by exact_mod_cast h)
  refine D.forced_limit l e R i q (fun d => a (dvd_mul_of_dvd_right d p)) h r _
    (fun n d => D.forced_sheet l e R i q.property.1
      ((strip_prime (D.positive n _).ne' q.property.1 a).mpr d) N)
    (D.moved_bound l e R i v) (D.moved_narrow l e R i v) ?_
  exact D.erased_mean q a (D.movedTransform l e R i v) (by have := D.large;simp;omega)
    (D.moved_inverse l e R i v) false (inv_pos.mpr u)
end
end Explicit.Design
