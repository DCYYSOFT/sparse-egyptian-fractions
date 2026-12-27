import Explicit.E4
namespace Explicit.Design
open Geometry Real Distribution Finset Products
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)

theorem design_e4 (h : 1940400 ≤ log H) (m : onset H ≤ M)
    (a : Label k) (ws : List Segment) (w v : Segment) (e : ws.length+2 ≤ 2*10^70) :
    let N := scale M
    let l := D.endpoint a N D.start
    let u := D.endpoint a N D.stop
    |log N/(u-l)*(∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊,
      coeff ((ws ++ [w,v]).map (·.window N)) n) - sectionValue ws w v| ≤
        1/√(log N) := by
  intro N l u
  have y : (10:ℝ)^71 ≤ H := by
    have g : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    rw [← log_le_log_iff (by positivity) g,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have r : u-l = D.S.slope a*(D.width*N) := by unfold u l endpoint width;ring
  apply e4 D.large m (design_span D m a)
  · rw [r]
    norm_num [endpoint,N]
    exact (D.image_ratio m a).le
  · exact e.trans ((by norm_num : 2*10^70 ≤ (10:ℕ)^71).trans (by exact_mod_cast y))
end
end Explicit.Design
