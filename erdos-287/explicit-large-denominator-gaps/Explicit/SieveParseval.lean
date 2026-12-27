import Explicit.SieveWave
namespace Explicit.SieveBound
open Complex Finset
open scoped ComplexConjugate
noncomputable section
variable (S : Finset ℕ) (z : ℕ → ℂ)

def trig (x : ℝ) := ∑ n ∈ S, z n * wave n x

theorem trig_cont : Continuous (trig S z) := by unfold trig wave;fun_prop

theorem trig_deriv (x : ℝ) :
    HasDerivAt (trig S z) (trig S (fun n => z n * freq n) x) x := by
  unfold trig
  simp only [mul_assoc]
  exact HasDerivAt.fun_sum (fun n _ => (wave_diff n x).const_mul _)

theorem parseval :
    (∫ x : ℝ in 0..1, ‖trig S z x‖^2) = ∑ n ∈ S, ‖z n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',trig,map_sum,map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    Continuous.intervalIntegrable (by unfold wave;fun_prop) _ _)]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    Continuous.intervalIntegrable (by unfold wave;fun_prop) _ _)]
  have e (m : ℕ) : (∫ x : ℝ in 0..1, z n * wave n x * (conj (z m) * conj (wave m x))) =
      z n * conj (z m) * (if n = m then 1 else 0) := by
    rw [← orth,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  simp [e,hn]
end
end Explicit.SieveBound
