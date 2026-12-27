import Explicit.GridMarks
namespace Explicit.Design
open Geometry Real Finset Mark Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (D : Design k H p)
theorem rough_free (m : onset H ≤ M) (c : Clear (scale M) p)
    (g : n ∈ D.grid (scale M)) (a : Label k) (r : rough (scale M) (D.F n a)) :
    (D.F n a).Coprime D.forbidden := by
  apply Nat.coprime_of_dvd
  intro q f u v
  rcases f.dvd_mul.mp v with t|t
  · have w := r q (Nat.mem_primeFactors.mpr ⟨f,u,(D.positive n a).ne'⟩)
    rw [coord,lt_div_iff₀ (D.log_pos_scale m)] at w
    have z := log_le_log (Nat.cast_pos.mpr f.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_mul_pos_right D.forbidden_pos) t))
    linarith [c.1,Products.cutoff_floor D.large m,Products.room D.large m]
  · exact D.safe n (mem_filter.mp g).2 q f t a u

theorem rough_sieve (m : onset H ≤ M) (c : Clear (scale M) p)
    (g : n ∈ D.grid (scale M)) (a : Label k) (r : rough (scale M) (D.F n a)) (x : ℝ) :
    sieve (1000*H) (scale M) (D.F n a) x =
      sieve (1000*H) (scale M) (D.reduced n a) x := by
  unfold sieve
  symm
  apply sum_subset
  · intro d t
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors t).trans (strip_dvd _ _),(D.positive n a).ne'⟩
  intro d t u
  have j := Nat.dvd_of_mem_divisors t
  have y : ¬Squarefree d := fun e => u (Nat.mem_divisors.mpr
    ⟨(strip_iff (D.positive n a).ne' e).mpr
      ⟨j,Nat.Coprime.of_dvd_left j (D.rough_free m c g a r)⟩,(strip_positive _ _).ne'⟩)
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree y]
end
end Explicit.Design
