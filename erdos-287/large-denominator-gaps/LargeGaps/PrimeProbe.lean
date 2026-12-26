import LargeGaps.UniformMean
namespace LargeGaps
open Finset ArithmeticFunction Filter
open scoped SchwartzMap
noncomputable section

def primeProbe (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (x : PrimitiveChar) :=
  ∑ n ∈ Ioc 0 X with n.Prime,
    kernelAt ψ N n * (((Real.log n)^2 : ℝ):ℂ) * x.val n

theorem power_probe (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N X : ℕ, 0 < X → ∀ x : PrimitiveChar,
      ‖primeProbe ψ N X x - probe ψ N X (logDerivAF vonMangoldt) x‖ ≤
        C*Real.sqrt X*Real.log X^2 := by
  obtain ⟨C,hc,h⟩ := rapid ψ 0
  simp only [pow_zero,one_mul] at h
  refine ⟨2*C,by positivity,?_⟩
  intro N X xp x
  let f := fun n => kernelAt ψ N n*(afVal (logDerivAF vonMangoldt) n*x.val n)
  have e : primeProbe ψ N X x = ∑ n ∈ Ioc 0 X with n.Prime, f n := by
    apply sum_congr rfl
    intro n m
    have z : afVal (logDerivAF vonMangoldt) n = (((Real.log n)^2:ℝ):ℂ) := by
      change (↑(vonMangoldt n * Real.log n):ℂ) = _
      rw [vonMangoldt_apply_prime (mem_filter.mp m).2,sq]
    unfold f
    rw [z,mul_assoc]
  have a := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ X by exact_mod_cast xp)
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast] at a
  let S := Icc 0 X
  have eq : (∑ n ∈ S with n.Prime, Real.log n) = ∑ n ∈ S with n.Prime, vonMangoldt n :=
    sum_congr rfl fun n m => (vonMangoldt_apply_prime (mem_filter.mp m).2).symm
  rw [eq,sub_eq_of_eq_add' (sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt).symm] at a
  rw [e,show probe ψ N X (logDerivAF vonMangoldt) x = ∑ n ∈ Ioc 0 X, f n from rfl,
    ← sum_filter_add_sum_filter_not (Ioc 0 X) Nat.Prime f,sub_add_cancel_left,norm_neg]
  have l := Real.log_nonneg (by exact_mod_cast xp : (1:ℝ) ≤ X)
  have d : ∑ n ∈ Ioc 0 X with ¬n.Prime, vonMangoldt n ≤ 2*Real.sqrt X*Real.log X :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (show Ioc 0 X ⊆ S from fun n m => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp m).2⟩))
      (fun _ _ _ => vonMangoldt_nonneg)) a
  apply (norm_sum_le _ _).trans
  rw [show 2*C*Real.sqrt X*Real.log X^2 = C*(2*Real.sqrt X*Real.log X)*Real.log X by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d hc.le) l)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro n m
  obtain ⟨np,nu⟩ := mem_Ioc.mp (mem_filter.mp m).1
  have g := Real.log_nonneg (by exact_mod_cast np : (1:ℝ) ≤ n)
  have v : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  rw [show f n = kernelAt ψ N n * (↑(vonMangoldt n*Real.log n:ℝ)*x.val n) from rfl,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (x.bound _))
    (norm_nonneg _))
  rw [mul_assoc C]
  exact mul_le_mul (h _).1 (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by positivity) (Nat.cast_le.mpr nu)) v) (by positivity) hc.le
end
end LargeGaps
