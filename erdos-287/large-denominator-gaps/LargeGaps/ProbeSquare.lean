import LargeGaps.ProbeLine
import LargeGaps.ProbeSize
import LargeGaps.CycleMean
namespace LargeGaps.Lines
open Finset
open scoped Classical SchwartzMap
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w c A B N X : ℕ} {L : Lines ι}
    {s : ℝ} {H : (ι → ℝ) → ℝ} {ψ : 𝓢(ℝ,ℂ)}

def probeSquare (L : Lines ι) (w c A B : ℕ) (H : (ι → ℝ) → ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) :=
  ∑ n ∈ Ioc 0 X with (A*n+B).Prime,
    (L.selected w c H N n:ℂ) * primeKernel ψ N (A*n+B)

theorem Screen.probe_expand (sc : L.Screen w c) (v : WindowRange ψ N X) (hn : 1 < N)
    (ap : 0 < A) (b : B^2 ≤ X) (hs : s ≤ 2) (h : narrow H s) :
    L.probeSquare w c A B H ψ N X =
    ∑ f : cutoff w (N^2) → Pick ι, (pairedCoeff H (Real.log N)⁻¹ f:ℂ) *
      probeAP ψ N X (A*modulus w*jointMod (underlying _) f) (A*sc.witness f+B) := by
  unfold probeSquare
  apply Eq.trans (sum_congr rfl (fun n m =>
    congrArg (fun y : ℝ => (y:ℂ)*primeKernel ψ N (A*n+B))
      (sc.selected_eq (mem_Ioc.mp (mem_filter.mp m).1).1 hn hs h)))
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [mul_assoc A,← probe_line v ap b,← filter_filter,mul_sum]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro n _
  simp only [sc.witness_iff,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,mul_ite,
    zero_mul,mul_zero]
end
end LargeGaps.Lines
