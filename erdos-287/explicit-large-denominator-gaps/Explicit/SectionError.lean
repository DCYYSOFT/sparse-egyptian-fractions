import Explicit.Fringe
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {N : ℕ} {l u δ K : ℝ} {f g : ℝ → ℝ}

def sectionValue (ws : List Segment) (w v : Segment) :=
  average (ws ++ [w]) (fun t => v.rho (1-t)) 0

theorem average_scale (ws : List Segment) (c : ℝ) (f : ℝ → ℝ) :
    average ws (fun t => c*f t) = fun t => c*average ws f t := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change w.cont (average ws _) = fun t => c*w.cont (average ws f) t
    rw [ih]
    funext t
    unfold Segment.cont
    simp_rw [mul_div_assoc,integral_const_mul]

theorem average_append (ws vs : List Segment) (f : ℝ → ℝ) :
    average (ws ++ vs) f = average ws (average vs f) := by
  simp only [average,List.foldr_append]

theorem average_diff (a : Regular f) (b : Regular g) (e : ∀ x, |f x-g x| ≤ K)
    (ws : List Segment) (t : ℝ) :
    |average ws f t-average ws g t| ≤ (10^71)^ws.length*K := by
  induction ws generalizing t with
  | nil => simpa [average] using e t
  | cons w ws ih =>
    rw [List.length_cons,pow_succ' (10^71:ℝ) ws.length,mul_assoc (10^71:ℝ) ((10^71)^ws.length)]
    exact cont_difference w (regular_average ws a) (regular_average ws b) ih t

theorem section_error (h : 0 < log N) (a : 0 < l) (b : l < u) (d : 0 ≤ δ)
    (i : 1-δ ≤ log l/log N) (j : log u/log N ≤ 1+δ)
    (ws : List Segment) (w v : Segment) :
    |log N/(u-l)*average (ws ++ [w,v]) (slab N l u) 0 - sectionValue ws w v| ≤
      (10^71)^ws.length*(10^211*δ) := by
  let f := fun t => log N/(u-l)*v.cont (slab N l u) t
  let g := fun t => v.rho (1-t)
  have r : Regular f := by
    obtain ⟨p,C,q⟩ := v.regular_cont (regular_slab N l u)
    refine ⟨measurable_const.mul p, |log N/(u-l)| * C,fun t => ?_⟩
    unfold f
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (q t) (abs_nonneg _)
  have s : Regular g := ⟨v.rho_meas.comp (by fun_prop : Measurable (fun t : ℝ => 1-t)),
    10^70,fun _ => v.rho_bound _⟩
  have e (t : ℝ) : |f t-g t| ≤ 10^140*δ + fringe δ v.a t + fringe δ v.b t := by
    apply pulse_error v h a b t
    intro x k
    apply rho_error
    obtain ⟨k₁,k₂⟩ := Set.mem_Ioc.mp k
    exact abs_le.mpr (by constructor <;> linarith)
  have y := average_diff (w.regular_cont r) (w.regular_cont s) (fringe_average w d r s v e) ws 0
  unfold sectionValue
  rw [average_append,average_append]
  have z : w.cont f = fun t => log N/(u-l)*w.cont (v.cont (slab N l u)) t :=
    average_scale [w] _ _
  rw [z,average_scale] at y
  exact y
end
end Explicit.Products
