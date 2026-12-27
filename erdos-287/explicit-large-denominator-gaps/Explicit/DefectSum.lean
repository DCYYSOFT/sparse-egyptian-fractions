import Explicit.DefectFiber
namespace Explicit.Products
open Real Distribution LargeGaps Finset
noncomputable section
variable {N p F q r l u d : ℕ} {A D : ℝ} {z : ℕ → ℝ}
variable (s : Context N p F q r l u A D z)
include s

theorem Context.fiber (a : d ∣ q) :
    ∑ n ∈ Ioc l u with n.gcd q = d, |z n| * ‖defect N p r (F*q) n‖ ≤
      2 * u / q * (A * (2^q.primeFactors.card/D)) := by
  obtain ⟨y,w⟩ := s.crt a
  have e := s.nn
  have f := s.dp
  refine (sum_le_sum (fun n t => w n (mem_filter.mp t).1 (mem_filter.mp t).2)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by split <;> positivity)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have g : (0:ℝ) < F*q := by exact_mod_cast s.pos
  have p' : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left s.pos)
  have h := (abs_le.mp (count_residue s.pos s.ord y)).2
  rw [Nat.cast_mul] at h
  have v : (F:ℝ)*q ≤ u := by exact_mod_cast s.wide
  have j : (q:ℝ) ≤ F*q := by exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right s.pos)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) p' j)
  have a' : 1 ≤ (u:ℝ)/(F*q) := (one_le_div g).mpr v
  have b' := div_le_div_of_nonneg_right (sub_le_self (u:ℝ) (Nat.cast_nonneg l)) g.le
  rw [mul_div_assoc]
  linarith

theorem Context.total :
    ∑ n ∈ Ioc l u, |z n| * ‖defect N p r (F*q) n‖ ≤
      2*u*A/D * (4^q.primeFactors.card/q) := by
  have t : 0 < q := Nat.pos_of_mul_pos_left s.pos
  have e := s.nn
  have f := s.dp
  rw [← sum_fiberwise_of_maps_to (t := q.divisors) (g := fun n => n.gcd q)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,t.ne'⟩)]
  refine (sum_le_sum (fun d a => s.fiber (Nat.mem_divisors.mp a).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have v := sf_count q t q.divisors (fun _ a => (Nat.mem_divisors.mp a).1)
    (fun _ a => s.sq.squarefree_of_dvd (Nat.mem_divisors.mp a).1)
  have b : (q.divisors.card:ℝ) ≤ 2^q.primeFactors.card := by exact_mod_cast v
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  ring
end
end Explicit.Products
