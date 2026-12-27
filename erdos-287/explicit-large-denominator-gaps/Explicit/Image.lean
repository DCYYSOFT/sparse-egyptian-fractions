import Explicit.Domain
namespace Explicit.Design
open Geometry Sieve Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
theorem parameter {n : ℕ} (h : onset H ≤ M) (t : n ∈ D.window (scale M)) :
    scale M < K H*(D.P*n+D.r) ∧
      (K H:ℝ)*(↑(D.P*n+D.r):ℝ) ≤ 1.000000075*scale M := by
  obtain ⟨a,b⟩ := D.domain.mp t
  rw [start,sizeFactor,div_mul_eq_mul_div] at a
  rw [stop,sizeFactor,div_mul_eq_mul_div] at b
  exact parameter_range D.S.pos D.P_pos D.range_r (D.at_scale h) a b

theorem compatible_all (n : ℕ) : D.S.compatible (D.P*n+D.r) := by
  intro a
  rw [mul_add,← mul_assoc,add_assoc]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (local_dvd _ _) _) _) (D.comp _)

theorem hit_scale {n : ℕ} (h : onset H ≤ M) (t : n ∈ D.window (scale M))
    {a b : Label k} (e : linked a.1 b.1) (x : (D.F n a).Prime) (y : (D.F n b).Prime) :
    Adjacent (scale M) (multiplier H k) := by
  obtain ⟨l,u⟩ := D.parameter h t
  apply D.S.unordered_hit (D.compatible_all n) (onset_room D.large h).1 l u e
  · rw [P,D.S.eval D.comp];exact x
  · rw [P,D.S.eval D.comp];exact y

theorem image_lower {n : ℕ} (t : n ∈ D.window (scale M)) (i : Label k) :
    scale M * exp (-((H:ℝ)^6)) < D.F n i := by
  have c := D.large
  have a : (10000:ℝ) ≤ H := by exact_mod_cast c
  have b : D.sizeFactor < exp ((H:ℝ)^6) := by
    refine lt_of_lt_of_le ?_ (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6)))
    linarith [D.size_pos,D.denominator_bound]
  have lt : exp (-((H:ℝ)^6)) ≤ D.start := by
    rw [exp_neg,start,← one_div]
    exact (one_div_le_one_div_of_le D.size_pos b.le).trans
      (div_le_div_of_nonneg_right (by norm_num) D.size_pos.le)
  rw [mul_comm]
  have g : n ≤ D.F n i := (Nat.le_mul_of_pos_left _ (D.S.slope_pos i)).trans (Nat.le_add_right _ _)
  exact ((mul_le_mul_of_nonneg_right lt (Nat.cast_nonneg _)).trans_lt
    (D.domain.mp t).1).trans_le (Nat.cast_le.mpr g)
end
end Explicit.Design
