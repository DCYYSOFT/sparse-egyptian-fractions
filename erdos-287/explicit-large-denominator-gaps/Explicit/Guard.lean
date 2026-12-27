import Explicit.PairClean
namespace Explicit.Design
open Geometry Real Finset Mark Products
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (D : Design k H p)
def guardAt (N : ℕ) (a : Label k) (n : ℕ) :=
  ∑ d ∈ (D.reduced n a).divisors, (ArithmeticFunction.moebius d:ℝ) *
    ramp (1000*H) 1 (10^70*coord N d)
def tinyCount (N : ℕ) (a : Label k) (n : ℕ) : ℝ :=
  ((D.F n a).primeFactors.filter fun q => coord N q ≤ 1/10^70).card

theorem guard_one (m : onset H ≤ M) (a : Label k) (r : rough (scale M) (D.F n a)) :
    D.guardAt (scale M) a n = 1 := by
  have t := D.log_pos_scale m
  have v : 0 < D.reduced n a := strip_positive _ _
  rw [guardAt,sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩)]
  · simp [coord,ramp_zero (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos)]
  intro d i u
  have z := (Nat.dvd_of_mem_divisors i).trans (strip_dvd D.forbidden (D.F n a))
  have h := rough_dvd t r (D.positive n a) z u
  have j := (lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos z (D.positive n a)))).mpr h
  rw [ramp_empty (by unfold eps; norm_num : eps < 1),mul_zero]
  rw [coord,← mul_div_assoc,le_div_iff₀ t]
  linarith

theorem count_tiny {N : ℕ} (a : Label k) (r : ¬rough N (D.F n a)) :
    1 ≤ D.tinyCount N a n := by
  unfold tinyCount
  unfold rough at r
  push Not at r
  obtain ⟨q,u,v⟩ := r
  exact_mod_cast (show 1 ≤ ((D.F n a).primeFactors.filter fun q => coord N q ≤ 1/10^70).card
    from card_pos.mpr ⟨q,mem_filter.mpr ⟨u,v⟩⟩)
end
end Explicit.Design
