import Explicit.TestSize
namespace Explicit.Mark
open Real Geometry Distribution Products Finset
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
open scoped Classical in
def clean (D : Design k H p) (a : Label k) (G : ℕ → ℝ) (n : ℕ) :=
  if Squarefree (D.F n a) then G n else 0

theorem clean_error (m : onset H ≤ M) (a : Label k) (G : ℕ → ℝ)
    (r : ∀ n, ¬rough (scale M) (D.F n a) → G n = 0)
    (e : ∀ n ∈ D.grid (scale M), |G n| ≤ exp (Z (scale M))) :
    |(D.weights l (scale M)).raw G - (D.weights l (scale M)).raw (clean D a G)| ≤
      scale M*exp (-Z (scale M)) := by
  classical
  have t := D.repeat_sum l m a G (fun n i => e n (mem_filter.mp i).1)
  rw [Design.repeats,sum_filter] at t
  unfold Weights.raw
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) t
  intro n _
  change D.sieveSum l (scale M) n ^ 2 * G n -
    D.sieveSum l (scale M) n ^ 2 * clean D a G n = _
  by_cases y : rough (scale M) (D.F n a)
  · by_cases b : Squarefree (D.F n a) <;> simp [clean,b,y]
  · simp [clean,y,r n y]

theorem clean_pair (m : onset H ≤ M) (a b : Label k) (i j : Entry) :
    let G := fun n => values D (scale M) a i n * values D (scale M) b j n
    |(D.weights l (scale M)).raw G - (D.weights l (scale M)).raw (clean D a G)| ≤
      scale M*exp (-Z (scale M)) := by
  intro G
  apply clean_error D l m a G
  · intro n r
    simp [G,values,U,r]
  · intro n t
    unfold G
    rw [abs_mul]
    refine (mul_le_mul (actual_size D m a t i) (actual_size D m b t j)
      (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [room D.large m]

theorem clean_single (m : onset H ≤ M) (a : Label k) (i : Entry) :
    let G := values D (scale M) a i
    |(D.weights l (scale M)).raw G - (D.weights l (scale M)).raw (clean D a G)| ≤
      scale M*exp (-Z (scale M)) := by
  intro G
  apply clean_error D l m a G
  · intro n r
    simp [G,values,U,r]
  · intro n t
    exact (actual_size D m a t i).trans (exp_le_exp.mpr (by linarith only [room D.large m]))
end
end Explicit.Mark
