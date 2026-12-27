import Explicit.RoundingError
namespace Explicit
open LargeGaps Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {H : ℕ}

theorem raw_small (d : Fintype.card ι ≤ H) (h : 10000 ≤ H) (q : Above (H^2))
    {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (x y : ι → ℂ)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    ‖raw univ e x y t q.val - 1‖ ≤ 1/2 := by
  rw [raw,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    localU_wave q ht he (hx i) (hy i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have a : (1:ℝ) ≤ q.val := by exact_mod_cast q.property.1.pos
  have b : (12:ℝ)*Fintype.card ι ≤ q.val := by
    exact_mod_cast (show 12*Fintype.card ι ≤ q.val by nlinarith [q.property.2])
  have c := b.trans (Real.self_le_rpow_of_one_le a (show 1 ≤ 1+t by linarith))
  have z : 0 < (q.val:ℝ)^(1+t) := by have := zero_lt_one.trans_le a; positivity
  field_simp
  linarith

theorem cutoff_top (w : ℕ) :
    Tendsto (LargeGaps.cutoff w) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup Subtype.val)] with n m
  intro q u
  exact cutoff_covers _ _ q ((le_sup u).trans m)

namespace Design
variable {k p : ℕ} (D : Design k H p)
def omitted := (LargeGaps.cutoff (H^2) D.forbidden).filter fun q => q.val ∣ D.forbidden

theorem split_pool {B : ℕ} (h : D.forbidden ≤ B) (f : Above (H^2) → ℂ) :
    ∏ q ∈ LargeGaps.cutoff (H^2) B, f q = (∏ q ∈ D.omitted, f q) * ∏ q ∈ D.poolAt B, f q := by
  have e : D.omitted = (LargeGaps.cutoff (H^2) B).filter fun q => q.val ∣ D.forbidden := by
    ext q
    simp only [omitted,mem_filter]
    exact ⟨fun g => ⟨cutoff_covers _ _ q ((Nat.le_of_dvd D.forbidden_pos g.2).trans h),g.2⟩,
      fun g => ⟨cutoff_covers _ _ q (Nat.le_of_dvd D.forbidden_pos g.2),g.2⟩⟩
  rw [e,poolAt,prod_filter_mul_prod_filter_not]
end Design
end
end Explicit
