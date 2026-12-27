import Explicit.MeshScale
namespace Explicit
open Real Finset
noncomputable section

theorem Weights.raw_diff {Ω : Type*} (W : Weights Ω) (f g : Ω → ℝ) {C : ℝ}
    (e : ∀ n ∈ W.space, |f n - g n| ≤ C) :
    |W.raw f-W.raw g| ≤ W.mass*C := by
  rw [Weights.raw,Weights.raw,← sum_sub_distrib,Weights.mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n t
  rw [← mul_sub,abs_mul,abs_of_nonneg (W.nn n t)]
  exact mul_le_mul_of_nonneg_left (e n t) (W.nn n t)

namespace Mark.Observable
open Geometry Distribution Products
variable {k H p M : ℕ} (o : Observable) (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)

theorem weighted_clean (m : onset H ≤ M) (a : Label k) (f u : ℕ → ℝ)
    (b : ∀ n ∈ D.grid (scale M), |f n| ≤ exp (10^76))
    (c : ∀ n ∈ D.grid (scale M), |u n| ≤ exp (10^76))
    (z : ∀ n ∈ D.grid (scale M), ¬rough (scale M) (D.F n a) → f n = 0) :
    let W := D.weights l (scale M)
    |W.raw (fun n => f n*u n)-W.raw (fun n => clean D a f n*u n)| ≤
      scale M*exp (-Z (scale M)) := by
  intro W
  classical
  have t := D.repeat_sum l m a (fun n => f n*u n) (by
    intro n i
    have y := (mem_filter.mp i).1
    rw [abs_mul]
    refine (mul_le_mul (b n y) (c n y) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [room D.large m])
  rw [Design.repeats,sum_filter] at t
  unfold Weights.raw
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) t
  intro n i
  change D.sieveSum l (scale M) n ^ 2 * (f n*u n) -
    D.sieveSum l (scale M) n ^ 2 * (clean D a f n*u n) = _
  by_cases y : rough (scale M) (D.F n a)
  · by_cases q : Squarefree (D.F n a) <;> simp [clean,q,y]
  · simp [clean,y,z n i y]

theorem raw_error (m : onset H ≤ M) (a : Label k) (u : ℕ → ℝ)
    (c : ∀ n ∈ D.grid (scale M), |u n| ≤ exp (10^76)) :
    let W := D.weights l (scale M)
    |W.raw (fun n => o.original D (scale M) a n*u n)-
      W.raw (fun n => o.approxAt g D (scale M) a n*u n)| ≤
      2*(scale M*exp (-Z (scale M))) + W.mass*exp (-(10:ℝ)^190) := by
  intro W
  let f := o.original D (scale M) a
  let r := o.approxAt g D (scale M) a
  have b := weighted_clean D l m a f u
    (fun n i => (o.original_size D m a i).trans (exp_le_exp.mpr (by norm_num)))
    c (fun _ _ => o.original_zero D a)
  have d := weighted_clean D l m a r u (fun n _ => o.approx_size g D m a n)
    c (fun _ => o.approx_zero g D m a)
  have e := W.raw_diff (fun n => clean D a f n*u n) (fun n => clean D a r n*u n)
    (C := exp (-(10:ℝ)^190)) (by
      intro n t
      rw [← sub_mul,abs_mul]
      refine (mul_le_mul (o.clean_close g D m a t) (c n t) (abs_nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp];norm_num)
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,
    (abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp e).1,(abs_le.mp e).2])
end Mark.Observable
end
end Explicit
