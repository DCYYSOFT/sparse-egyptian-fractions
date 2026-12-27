import Explicit.LongCycle
import Explicit.ExceptionalLimit
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Filter
open scoped Topology Classical
noncomputable section
variable {k H p M N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R S : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))
theorem const_limit {x y : ℝ} {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 y))
    (h : ∀ᶠ n in atTop, f n = x) : x = y :=
  tendsto_nhds_unique tendsto_const_nhds (t.congr' h)

def cycleSum (N q : ℕ) :=
  ∑ n ∈ D.fullGrid (D.longPeriod q N), if q ∣ D.F n (e (.inr i)) then
    D.pairedAt e (D.sheet l e R) (D.sheet l e S) N n else 0

theorem sheet_cycle (m : onset H ≤ M) (r : radius R + radius S ≤ 6) :
    D.cycleSum l e R S i (scale M) 1 =
      (D.longPeriod 1 (scale M):ℝ)/D.modulus * D.pairMain l e R S false (scale M) := by
  have t := D.attached_limit l e m R S (by simp) false
  apply const_limit (tendsto_const_nhds.mul t)
  filter_upwards [eventually_ge_atTop (D.longCeiling (D.longPeriod 1 (scale M)))] with B b
  have h : 1 < scale M := by have := (onset_room D.large m).1;omega
  have y := D.long_cycle e (e (.inr i)) (Or.inl rfl) (Nat.coprime_one_left _) h b
    (D.sheet_narrow l e R) (D.sheet_narrow l e S) r
    (D.pairedAt e (D.sheet l e R) (D.sheet l e S) (scale M))
  simp only [D.control_one,Nat.cast_one,div_one] at y
  symm
  apply y
  intro n v _
  rw [D.control_one]
  exact twin_sieve (D.pulled_isolated e e.injective v) _ _ _

theorem forced_cycle (a : ¬q.val ∣ D.modulus) (h : 1 < N)
    (r : radius R ≤ 1) (A : (Fin (H-2) ⊕ Fin 2 → ℝ) → ℝ)
    (g : ∀ n, q.val ∣ D.F n (e (.inr i)) →
      LargeGaps.sieveSum (D.forcedPull e i q.val n) A (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled e n) (D.sheet l e R) (log N)⁻¹)
    (c : narrow A (radius R))
    {V : ℝ} (t : Tendsto (fun B => signedMean false ((D.poolAt B).erase q) A (log N)⁻¹)
      atTop (𝓝 V)) :
    D.cycleSum l e R R i N q.val = (D.longPeriod q.val N:ℝ)/D.modulus/q.val * V := by
  apply const_limit (tendsto_const_nhds.mul t)
  filter_upwards [eventually_ge_atTop (D.longCeiling (D.longPeriod q.val N))] with B b
  have y := D.long_cycle e (e (.inr i)) (Or.inr q.property.1)
    (q.property.1.coprime_iff_not_dvd.mpr a) h b c c (by linarith)
    (D.pairedAt e (D.sheet l e R) (D.sheet l e R) N)
  simp only [D.control_erase B q] at y
  symm
  apply y
  intro n v d
  rw [D.control_erase B q,pairedAt,← g n d,twin_sieve (D.forced_isolated e i q v d a)]
  simp only [D.forced_hits]
end
end Explicit.Design
