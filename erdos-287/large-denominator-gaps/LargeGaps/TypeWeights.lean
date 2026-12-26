import LargeGaps.TypeOne
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

theorem cut_mu_abs (D n : ℕ) : |afCut D μ n| ≤ 1 := by
  rw [afCut_value]
  split
  · rw [intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n := n))
  simp

theorem cut_mixed (D n : ℕ) :
    |(afCut D μ * afCut D vonMangoldt) n| ≤ Real.log n := by
  rw [mul_comm,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun i j => afCut D vonMangoldt i * afCut D μ j),← vonMangoldt_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (cut_mu_abs _ _)).trans
  rw [afCut_value]
  split
  · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
  rw [abs_zero]; exact vonMangoldt_nonneg

theorem log_nat_mono {X : ℕ} : MonotoneOn log (Set.Icc 1 X) := by
  intro i hi j _ le
  have p : 0 < i := hi.1
  exact Real.log_le_log (by positivity : (0:ℝ) < i) (Nat.cast_le.mpr le)

theorem log_nat_nn {X n : ℕ} (h : n ∈ Icc 1 X) : 0 ≤ log n :=
  Real.log_nonneg (by exact_mod_cast (mem_Icc.mp h).1 : (1:ℝ) ≤ n)

theorem zeta_nz {n : ℕ} (p : 0 < n) : (ζ : ArithmeticFunction ℝ) n = 1 := by
  rw [natCoe_apply,zeta_apply_ne p.ne',Nat.cast_one]

theorem zeta_nat_mono {X : ℕ} : MonotoneOn (ζ : ArithmeticFunction ℝ) (Set.Icc 1 X) := by
  intro i hi j hj _
  rw [zeta_nz hi.1,zeta_nz hj.1]
end
end LargeGaps
