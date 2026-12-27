import Explicit.Twins
namespace Explicit.Lattice.Rays
open Finset Mark
noncomputable section
variable {m j k : ℕ} {s : ℝ}

def soft (j m : ℕ) (s : ℝ) : SeqR :=
  fun t => (profile j m s t+profile j m s (t+1))/2

def blend (j m : ℕ) (s : ℝ) (k : ℕ) : SeqR := fun t => m*soft j m s (k+t)

theorem twin_shift (i k t : ℕ) :
    twin ((i:ℤ)+1-k) t =
      (knot (↑(i+1:ℕ)) (k+t)+knot (↑(i+1:ℕ)) (k+t+1))/2 := by
  unfold twin knot hinge
  push_cast
  ring_nf

theorem blend_eq (q : Fine m) (h : Radius s) (j k t : ℕ) :
    blend j m s k t = ∑ i ∈ range m, curvature j m s i*twin ((i:ℤ)+1-k) t := by
  have u : s ≤ 1 := h.high.trans (by norm_num)
  simp only [twin_shift,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,
    weighted_profile q.pos h.pos u,blend,soft]

theorem blend_eval {F : SeqR → ℝ} (p : Sampled F) (q : Fine m) (h : Radius s) (j k : ℕ) :
    F (blend j m s k) = ∑ i ∈ range m, curvature j m s i*F (twin ((i:ℤ)+1-k)) := by
  obtain ⟨S,c,u⟩ := p
  simp only [u,blend_eq q h,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem blend_bound {F : SeqR → ℝ} (p : Sampled F) (v : 0 < j) (q : Fine m)
    (h : Radius s) (u : k ≤ m) {A B : ℝ}
    (e : ∀ i, node m (s-k/m) i ∧ node m (s-k/m) (i-1) → |F (twin i)-A| ≤ B) :
    |F (blend j m s k)-slope j m s 0*A| ≤ slope j m s 0*B := by
  rw [blend_eval p q h,← bend_mass q.pos h.pos (h.high.trans (by norm_num)),
    sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases z : curvature j m s i = 0
  · simp [z]
  have b := bend_nonneg v q.pos h.pos i
  rw [← mul_sub,abs_mul,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_left (e _ (near_pair q h u z)) b
end
end Explicit.Lattice.Rays
