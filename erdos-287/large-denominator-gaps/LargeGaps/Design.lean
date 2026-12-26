import LargeGaps.Ordinary
import LargeGaps.Growth
import LargeGaps.Extra
import LargeGaps.Atoms
namespace LargeGaps
open Finset Filter MeasureTheory Lines
open scoped Topology
noncomputable section

structure Design {h : ℕ} (L : Lines (Fin h)) (a b δ : ℝ) where
  w : ℕ
  c : ℕ
  screen : L.Screen w c
  wide : h+1 ≤ w
  size : 2 ≤ h
  deep : 0 < depth h
  left : 0 < a
  room : a < b
  pos : 0 < δ
  upper : δ < 1/8

namespace Design
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

include D
theorem step : 0 < spacing δ h :=
  spacing_pos D.pos (by have := D.size; omega) D.deep

def full := tensorSum (boxes (Fin h) (scaleCount h) (reach h)) (boxLine D.step)
def points := sample D.w D.c a b
def total := L.sumSquare D.w D.c a b D.full
def prob (N n : ℕ) := sieveSum (L.eval n) D.full (Real.log N)⁻¹ ^ 2 / D.total N
def base := (b-a)/modulus D.w * ratio D.w h 0

theorem narrow_full : narrow D.full δ := by
  have u := boxes_narrow (ι := Fin h) D.step (scaleCount h) (reach h)
  rw [support_spacing δ (by have := D.size; omega) D.deep] at u
  exact u

theorem base_pos : 0 < D.base :=
  mul_pos (div_pos (sub_pos.mpr D.room) (by exact_mod_cast modulus_pos D.w))
    (ratio_positive (Nat.le_of_succ_le D.wide))

theorem shape_ok : Shape δ h := shape D.pos (by have := D.size; omega) D.deep

theorem total_limit :
    Tendsto (fun N : ℕ => D.total N * Real.log N ^ h / N) atTop (𝓝 (D.base * fullI δ h)) := by
  have u := D.screen.ordinary D.left D.room (by simpa using D.wide)
    (boxes (Fin h) (scaleCount h) (reach h)) (boxLine D.step) D.pos.le
    (by linarith [D.upper] : 2*δ<1) D.narrow_full
  rw [primary_eq,Fintype.card_fin,← mul_assoc] at u
  exact u

theorem total_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, C*N/Real.log N^h ≤ D.total N := by
  have p := mul_pos D.base_pos D.shape_ok.ipos
  refine ⟨_,half_pos p,?_⟩
  filter_upwards [D.total_limit.eventually (lt_mem_nhds (half_lt_self p)),eventually_gt_atTop 1]
    with N hn hN
  have np : (1:ℝ)<N := by exact_mod_cast hN
  have lp := Real.log_pos np
  rw [div_le_iff₀ (by positivity)]
  exact ((lt_div_iff₀ (by positivity : (0:ℝ)<N)).mp hn).le

theorem probability :
    ∀ᶠ N : ℕ in atTop, 0 < D.total N ∧ (∀ n ∈ D.points N, 0 ≤ D.prob N n) ∧
      (∑ n ∈ D.points N, D.prob N n) = 1 := by
  obtain ⟨C,hc,u⟩ := D.total_lower
  filter_upwards [u,eventually_gt_atTop 1] with N hn hN
  have lp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hN)
  have p := lt_of_lt_of_le (by positivity) hn
  refine ⟨p,fun n _ => div_nonneg (sq_nonneg _) p.le,?_⟩
  unfold prob
  rw [← sum_div]
  exact div_self p.ne'

theorem small_atoms {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ D.points N, D.prob N n ≤ (N:ℝ)^(-1+η) := by
  obtain ⟨C,hc,u⟩ := D.total_lower
  obtain ⟨K,hk,bound⟩ := tensor_bound _ _ D.narrow_full
  have hp : 0 < h := by have := D.size; omega
  obtain ⟨B,hb,v⟩ := divisor_weight hp he hk
  filter_upwards [u,L.value_size D.left (D.left.trans D.room),atom_bound (h := h) he hb hc,
    eventually_gt_atTop 1] with N hn sz est hN n m
  have z := sz n (mem_filter.mp m).1
  have dv : ∀ r ∈ squareTuples (L.eval n), ∀ i, r i ∣ L.eval n i := fun r hr i =>
    ((mem_squareTuples (fun i => (z i).1)).mp hr i).1
  have pp : ∀ r ∈ squareTuples (L.eval n), ∀ i, 0 < r i :=
    fun r hr i => Nat.pos_of_dvd_of_pos (dv r hr i) (z i).1
  apply est _ _ (sq_nonneg _) _ hn
  exact v N _ _ _ z dv pp (fun r hr => coeff_bound bound hN r (pp r hr))
end Design
end
end LargeGaps
