import Explicit.GeoCycle
namespace Explicit.Lattice
open Finset PowerSeries
noncomputable section

theorem pair_gen (a b : ℝ) :
    gen (fun i => (1-a^i)*(1-b^i)) =
      1 + C ((1-a)*(1-b))*(X*(geo (a*b)*geo 1)) := by
  have h : (fun i : ℕ => (1-a^i)*(1-b^i)) =
      (fun i => (-a^i + -b^i) + ((a*b)^i + (1:ℝ)^i)) := by
    funext i
    rw [mul_pow,one_pow]
    ring
  have e : lin a * lin b = lin (a*b)*lin 1 + C ((1-a)*(1-b))*X := by
    simp only [lin,map_mul,map_sub,map_one]
    ring
  rw [h,gen_add,gen_add,gen_add,gen_neg,gen_neg,e]
  change _ * (geo (a*b)*geo 1) = _
  rw [add_mul,mul_mul_mul_comm (lin (a*b)),geo_lin,geo_lin,mul_one,mul_assoc]

theorem pair_cycle (a b : ℝ) (r : ℕ) :
    series (fun i => (1-a^i)*(1-b^i)) (r+1) =
      ∑ i ∈ range (r+1), (a^i-a^(i+1))*(b^i-b^(i+1)) := by
  have e := congrArg (coeff (r+1)) (pair_gen a b)
  rw [gen,coeff_mk,map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero _),zero_add,
    coeff_C_mul,coeff_succ_X_mul,coeff_convolution,mul_sum] at e
  refine e.trans (sum_congr rfl fun i _ => ?_)
  rw [coeff_geo,coeff_geo,one_pow,mul_pow,pow_succ a,pow_succ b]
  ring
end
end Explicit.Lattice
