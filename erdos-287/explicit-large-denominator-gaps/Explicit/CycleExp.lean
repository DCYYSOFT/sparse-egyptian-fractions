import Explicit.Cycle
namespace Explicit.Lattice
open Finset
noncomputable section
variable (f : ℕ → ℝ)

theorem cycle_vanish {r d : ℕ} (h : r < d) : cycle f d r = 0 := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    rw [cycle_step]
    refine sum_eq_zero fun i t => ?_
    have g := mem_Ioc.mp t
    rw [ih (show r-i < d by omega),mul_zero,zero_div]

def series (r : ℕ) := ∑ d ∈ range (r+1), cycle f d r / d.factorial

theorem series_zero : series f 0 = 1 := by simp [series,cycle,ordered]

theorem series_extend {r n : ℕ} (h : r ≤ n) :
    series f r = ∑ d ∈ range (n+1), cycle f d r / d.factorial := by
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro d _ e
  rw [mem_range] at e
  rw [cycle_vanish f (show r < d by omega),zero_div]

theorem series_recur {r : ℕ} (p : 0 < r) :
    r*series f r = ∑ i ∈ Ioc 0 r, f i*series f (r-i) := by
  have a : cycle f 0 r = 0 := by simp [cycle,ordered,p.ne']
  rw [series,sum_range_succ',a,zero_div,add_zero,mul_sum]
  have t (d : ℕ) : (r:ℝ)*(cycle f (d+1) r/(d+1).factorial) =
      ∑ i ∈ Ioc 0 r, f i*(cycle f d (r-i)/d.factorial) := by
    simp_rw [← mul_div_assoc,← sum_div]
    rw [cycle_recur,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    exact mul_div_mul_left _ _ (by positivity)
  simp_rw [t]
  rw [sum_comm]
  refine sum_congr rfl fun i h => ?_
  have e := mem_Ioc.mp h
  rw [← mul_sum,series_extend f (show r-i ≤ r-1 by omega),Nat.sub_add_cancel p]

theorem series_one (r : ℕ) : series (fun _ => 1) r = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases a : r = 0
    · rw [a,series_zero]
    have p := Nat.pos_of_ne_zero a
    apply mul_left_cancel₀ (Nat.cast_pos.mpr p : (0:ℝ) < r).ne'
    rw [series_recur _ p,mul_one]
    have e (i : ℕ) (h : i ∈ Ioc 0 r) : 1*series (fun _ => 1) (r-i) = 1 := by
      have y := mem_Ioc.mp h
      rw [ih _ (by omega),one_mul]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one]
end
end Explicit.Lattice
