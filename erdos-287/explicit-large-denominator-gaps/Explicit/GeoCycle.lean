import Explicit.CycleSeries
namespace Explicit.Lattice
open Finset PowerSeries
noncomputable section

def geo (a : ℝ) := gen (fun i => a^i)
def lin (a : ℝ) : PowerSeries ℝ := 1-C a*X

theorem coeff_geo (a : ℝ) (r : ℕ) : coeff r (geo a) = a^r := by
  rw [geo,gen,coeff_mk]
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases p : r = 0
    · rw [p,series_zero,pow_zero]
    have b := Nat.pos_of_ne_zero p
    apply mul_left_cancel₀ (Nat.cast_pos.mpr b : (0:ℝ) < r).ne'
    rw [series_recur _ b]
    have e (i : ℕ) (h : i ∈ Ioc 0 r) : a^i*series (fun i => a^i) (r-i) = a^r := by
      have t := mem_Ioc.mp h
      rw [ih _ (by omega),← pow_add,Nat.add_sub_of_le t.2]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

theorem geo_lin (a : ℝ) : lin a * geo a = 1 := by
  apply PowerSeries.ext
  intro r
  rw [lin,sub_mul,one_mul,mul_assoc,map_sub,coeff_geo,coeff_C_mul,coeff_one]
  cases r with
  | zero => simp [coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul,coeff_geo,pow_succ',sub_self,ite_eq_right (Nat.succ_ne_zero _)]

theorem gen_zero : gen (fun _ => 0) = 1 := by
  symm
  apply gen_unique
  · simp
  · have z : shift (fun _ => 0) = 0 := by ext n;rw [shift,coeff_mk,map_zero]
    rw [z,zero_mul,derivative.map_one_eq_zero]

theorem gen_neg (a : ℝ) : gen (fun i => -a^i) = lin a := by
  have e := gen_add (fun i => -a^i) (fun i => a^i)
  simp only [neg_add_cancel,gen_zero] at e
  change 1 = _ * geo a at e
  calc
    _ = gen (fun i => -a^i)*(lin a*geo a) := by rw [geo_lin,mul_one]
    _ = lin a*(gen (fun i => -a^i)*geo a) := by ring
    _ = _ := by rw [← e,mul_one]
end
end Explicit.Lattice
