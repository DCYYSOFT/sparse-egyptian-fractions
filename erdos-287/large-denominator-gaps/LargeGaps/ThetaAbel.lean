import LargeGaps.CharTheta
import LargeGaps.LogIncrement
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

theorem theta_abel (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (x : PrimitiveChar) :
    primeProbe ψ N X x =
      probeFactor ψ N X * x.theta X - ∑ k ∈ Ico 1 X,
        (probeFactor ψ N (k+1)-probeFactor ψ N k)*x.theta k := by
  let S := (Ioc 0 X).filter Nat.Prime
  have eq (k : ℕ) (m : k ∈ Ico 1 X) :
      x.theta k = ∑ n ∈ S with n ≤ k, (Real.log n:ℂ)*x.val n := by
    have := (mem_Ico.mp m).2
    unfold PrimitiveChar.theta
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [S,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨p,l⟩,z⟩ => ⟨⟨⟨p,l.trans this.le⟩,z⟩,l⟩,fun ⟨⟨⟨p,_⟩,z⟩,l⟩ => ⟨⟨p,l⟩,z⟩⟩
  rw [sum_congr rfl (fun k m => congrArg (fun y => (probeFactor ψ N (k+1)-probeFactor ψ N k)*y) (eq k m)),
    PrimitiveChar.theta,mul_sum]
  simp_rw [sum_filter (s := S),mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := Ico 1 X),← sum_sub_distrib]
  apply sum_congr rfl
  intro n m
  obtain ⟨p,t⟩ := mem_Ioc.mp (mem_filter.mp m).1
  rw [← sum_filter,show (Ico 1 X).filter (fun k => n ≤ k) = Ico n X by
    ext k; simp only [mem_filter,mem_Ico]; omega,← sum_mul,sum_Ico_sub (probeFactor ψ N) t]
  simp only [probeFactor,Complex.ofReal_pow]
  ring
end
end LargeGaps
