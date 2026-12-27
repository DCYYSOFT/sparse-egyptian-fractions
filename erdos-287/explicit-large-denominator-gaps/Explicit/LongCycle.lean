import Explicit.LongPeriod
namespace Explicit.Design
open Geometry Real Finset LargeGaps
open scoped Classical
noncomputable section
variable {k H p B q N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Design k H p)
variable (E : ι → Label k) (a : Label k)

def longCeiling (T : ℕ) := (Ioc 0 T).sup fun n => univ.sup (D.F n)

theorem long_cycle (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (hn : 1 < N) (b : D.longCeiling (D.longPeriod q N) ≤ B)
    {A C : (ι → ℝ) → ℝ} {s t : ℝ} (g : narrow A s) (j : narrow C t) (r : s+t ≤ 6)
    (V : ℕ → ℝ)
    (ex : ∀ n, (∀ i, D.F n i ≤ B) → q ∣ D.F n a →
      V n = ∑ f : D.controlPool B q → Pick ι,
        if hits (D.pulled E n) (D.controlPool B q) f then twin (D.controlPool B q) A C N f else 0) :
    (∑ n ∈ D.fullGrid (D.longPeriod q N), if q ∣ D.F n a then V n else 0) =
      (D.longPeriod q N:ℝ)/D.modulus/q * pairedMean false (D.controlPool B q) A C (log N)⁻¹ := by
  let T := D.longPeriod q N
  let S := D.controlPool B q
  have p : 0 < q := v.elim (fun e => e.symm ▸ Nat.one_pos) Nat.Prime.pos
  have y : 1 ≤ (N:ℝ) := by exact_mod_cast hn.le
  trans ∑ f : S → Pick ι, twin S A C N f * ∑ n ∈ D.fullGrid T, if q ∣ D.F n a then
      (if hits (D.pulled E n) S f then (1:ℝ) else 0) else 0
  · simp only [mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro n h
    have w : ∀ i, D.F n i ≤ B := fun i =>
      (le_sup (f := D.F n) (mem_univ i)).trans ((le_sup
        (f := fun n => univ.sup (D.F n)) (mem_filter.mp h).1).trans b)
    by_cases d : q ∣ D.F n a
    · rw [ite_eq_left d,ex n w d]
      simp only [S,d,ite_true,mul_ite,mul_one,mul_zero]
    simp [d]
  rw [pairedMean,mul_sum]
  apply sum_congr rfl
  intro f _
  let z := jointMod (underlying S) f
  change twin S A C N f * _ = _ * ((denom false z:ℝ)⁻¹ * twin S A C N f)
  by_cases h : twin S A C N f = 0
  · simp [h]
  have le : z ≤ N^6 := by
    have d := (twin_size S g j hn f h).trans (rpow_le_rpow_of_exponent_le y r)
    norm_num at d
    exact_mod_cast d
  have d := D.long_period_dvd p (joint_pos (underlying_prime S) f) le
  rw [D.long_count E a f v u d]
  simp only [T,z,S,denom,Bool.false_eq_true,ite_false,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring
end
end Explicit.Design
