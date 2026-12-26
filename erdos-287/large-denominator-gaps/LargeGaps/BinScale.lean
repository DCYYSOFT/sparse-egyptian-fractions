import LargeGaps.WeightEnergy
import Mathlib.Data.Nat.Sqrt
namespace LargeGaps
open Filter Finset
open scoped Topology
noncomputable section

theorem total_two (J : ℕ) : binTotal J ≤ 2 := by
  unfold binTotal binWidth
  simp_rw [← inv_pow]
  rw [Fin.sum_univ_eq_sum_range (fun n => (2:ℝ)⁻¹^n)]
  linarith [geom_sum_mul (2:ℝ)⁻¹ J,show 0 ≤ (2:ℝ)⁻¹^J by positivity]

def depth (h : ℕ) := Nat.sqrt (Nat.log 2 h)
def scaleCount (h : ℕ) := depth h ^ 2
def reach (h : ℕ) : ℝ := 4*h*(depth h:ℝ)^3
def spacing (δ : ℝ) (h : ℕ) : ℝ := δ/(8*h*(depth h:ℝ)^3)
def loss (h : ℕ) : ℝ := 1/(2*(depth h:ℝ))

theorem bins_bound {h : ℕ} (hp : 0 < h) : 2^scaleCount h ≤ h :=
  (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.sqrt_le' _)).trans
    (Nat.pow_log_le_self 2 hp.ne')

theorem depth_grows {g : ℕ} (hg : 0 < g) :
    Tendsto (fun k : ℕ => depth (g*k)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (2^(m^2))] with k hk
  have h := hk.trans (Nat.le_mul_of_pos_left k hg)
  exact Nat.le_sqrt'.mpr ((Nat.le_log_iff_pow_le (by decide : (1:ℕ)<2)
    (show g*k ≠ 0 from (lt_of_lt_of_le (by positivity) h).ne')).mpr h)

theorem depth_real {g : ℕ} (hg : 0 < g) :
    Tendsto (fun k : ℕ => (depth (g*k):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (depth_grows hg)

theorem loss_limit {g : ℕ} (hg : 0 < g) :
    Tendsto (fun k : ℕ => loss (g*k)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((depth_real hg).const_mul_atTop (by norm_num : (0:ℝ)<2))

variable {h : ℕ} {δ : ℝ}

theorem spacing_pos (hd : 0 < δ) (hp : 0 < h) (hl : 0 < depth h) : 0 < spacing δ h := by
  unfold spacing
  positivity

theorem reach_pos (hp : 0 < h) (hl : 0 < depth h) : 0 < reach h := by
  unfold reach
  positivity

theorem support_spacing (δ : ℝ) (hp : 0 < h) (hl : 0 < depth h) :
    2*spacing δ h * reach h = δ := by
  unfold spacing reach
  field_simp
  ring

theorem spacing_width (hd : 0 < δ) (hp : 0 < h) (hl : 0 < depth h) :
    spacing δ h * 2^scaleCount h ≤ δ/(8*(depth h:ℝ)^3) := by
  have e : (2:ℝ)^scaleCount h ≤ h := by exact_mod_cast bins_bound hp
  apply (mul_le_mul_of_nonneg_left e (spacing_pos hd hp hl).le).trans
  unfold spacing
  exact le_of_eq (by field_simp)

theorem loss_half (hl : 0 < depth h) : loss h ≤ 1/2 := by
  have p : (1:ℝ) ≤ depth h := by exact_mod_cast hl
  unfold loss
  gcongr
  linarith

theorem mass_room (hl : 0 < depth h) {n : ℕ} (hn : n ≤ h) :
    (n:ℝ)*scaleCount h ≤ reach h/2*loss h := by
  have q : (n:ℝ) ≤ h := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)).trans
  unfold scaleCount reach loss
  rw [Nat.cast_pow]
  exact le_of_eq (by field_simp; ring)

theorem completion_room (hp : 0 < h) (hl : 0 < depth h) :
    (1:ℝ)*2^scaleCount h ≤ reach h/2 := by
  have e : (2:ℝ)^scaleCount h ≤ h := by exact_mod_cast bins_bound hp
  have p : (1:ℝ) ≤ depth h := by exact_mod_cast hl
  have u := mul_le_mul_of_nonneg_left (one_le_pow₀ p (n := 3)) (Nat.cast_nonneg (α := ℝ) h)
  unfold reach
  linarith
end
end LargeGaps
