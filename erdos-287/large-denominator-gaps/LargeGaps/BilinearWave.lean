import LargeGaps.LogWave
namespace LargeGaps
open Finset MeasureTheory FourierTransform
open scoped SchwartzMap
noncomputable section

def waveL1 (ψ : 𝓢(ℝ,ℂ)) := ∫ t, ‖𝓕⁻ ψ t‖

def twistBlock (S : Finset ℕ) (a : ℕ → ℂ) (x : PrimitiveChar) (t : ℝ) :=
  ∑ m ∈ S, logWave t m * a m * x.val m

def bilinearBlock (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (S T : Finset ℕ)
    (a b : ℕ → ℂ) (x : PrimitiveChar) :=
  ∑ m ∈ S, ∑ n ∈ T, ψ (Real.log (↑(m*n:ℕ)) - Real.log N)*(a m*b n*x.val (m*n))

variable (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (S T : Finset ℕ) (a b : ℕ → ℂ) (x : PrimitiveChar)

theorem wave_expand (t : ℝ) :
    logKernel ψ N t * twistBlock S a x t * twistBlock T b x t =
      ∑ m ∈ S, ∑ n ∈ T, logKernel ψ N t * logWave t m * logWave t n * (a m*b n*x.val (m*n)) := by
  rw [twistBlock,twistBlock,mul_sum (s := S),sum_mul]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  exact sum_congr rfl fun n _ => by rw [x.mult]; ring

theorem wave_pair_integrable :
    Integrable (fun t => logKernel ψ N t * twistBlock S a x t * twistBlock T b x t) := by
  simp_rw [wave_expand]
  exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
    log_wave_integrable ψ N m n _

theorem bilinear_wave (hs : ∀ m ∈ S, 0 < m) (ht : ∀ n ∈ T, 0 < n) :
    bilinearBlock ψ N S T a b x =
      ∫ t, logKernel ψ N t * twistBlock S a x t * twistBlock T b x t := by
  simp_rw [wave_expand]
  unfold bilinearBlock
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · exact sum_congr rfl fun n hn => by
        rw [wave_inverse ψ N (hs m hm) (ht n hn),integral_mul_const]
    exact fun n _ => log_wave_integrable ψ N m n _
  exact fun m _ => integrable_finsetSum _ fun n _ => log_wave_integrable ψ N m n _
end
end LargeGaps
