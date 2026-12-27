import Explicit.ControlPrime
namespace Explicit.Design
open Geometry Real Finset LargeGaps Distribution Products
noncomputable section
variable {k H p B d M : ℕ} (D : Design k H p)

theorem control_box_cost (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k)
    (ws : List Window) (g : ∀ w ∈ ws, valid (scale M) w)
    (lo : 2 ≤ ws.length) (hi : ws.length ≤ 2*10^70) :
    ∑ q ∈ controlLevels (scale M), copies H q * D.boxErr a (scale M) ws q ≤
      scale M * exp (-Distribution.Z (scale M)/12) := by
  rcases ws with _|⟨w,_|⟨t,ws⟩⟩ <;> try simp at lo
  refine le_trans ?_ (product_cost D.large m c (design_span D m a)
    (g w (by simp)) (g t (by simp)) hi (D.base_pos a) _ (fun _ u => D.control_scaled_level m a u))
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (err_nn _ _ _ _ _ _ _)
  unfold copies
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) H]) _
theorem control_box_ap (m : onset H ≤ M) (a : Label k)
    (ws : List Window) (g : ∀ w ∈ ws, valid (scale M) w)
    (hi : ws.length ≤ 2*10^70) :
    D.ControlAP a (scale M) (coeff ws) (D.boxFactor a (scale M) ws) (D.boxErr a (scale M) ws) := by
  intro n i r b c v j
  have y := product_ap D.large m (design_span D m a) g hi (D.control_scaled_level m a i)
    c b (D.base_small m a) v j
  rw [Nat.totient_mul j,Nat.cast_mul,← div_div] at y
  exact y

theorem control_algebra (m : onset H ≤ M) (a : Label k) (ws : List Window) :
    let N := scale M
    let u := D.endpoint a N D.start
    let v := D.endpoint a N D.stop
    D.boxFactor a N ws * log N =
      D.primeFactor a N * (log N/(v-u) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, coeff ws n) := by
  intro N u v
  have e : v-u = D.S.slope a*(D.width*N) := by unfold u v endpoint width;ring
  have r := (exp_pos _).trans D.endpoints.1
  have b := D.S.slope_pos a
  have y := Nat.totient_pos.mpr (D.base_pos a)
  have q := scale_pos D.large m
  rw [e,primeFactor,boxFactor]
  unfold u v N
  field_simp
end
end Explicit.Design
