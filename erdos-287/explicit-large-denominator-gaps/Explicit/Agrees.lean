import Explicit.JointLoss
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section

def agrees (f g : ℕ → Stat) := ∀ d : ℕ, ∃ B K : ℝ, ∀ m : ℕ, 0 < m →
  ∀ y, Close B (K/m) (f m d y) (g m d y)

theorem agrees.mul {f g u v : ℕ → Stat} (a : agrees f g) (b : agrees u v) :
    agrees (fun m d y => f m d y*u m d y) (fun m d y => g m d y*v m d y) := by
  intro d
  obtain ⟨B,K,h⟩ := a d
  obtain ⟨D,L,t⟩ := b d
  refine ⟨B*D,B*L+K*D,fun m q y => ?_⟩
  rw [show (B*L+K*D)/m = B*(L/m)+K/m*D by ring]
  exact (h m q y).mul (t m q y)

theorem profile_close {j m : ℕ} {s : ℝ} (p : 0 < j) (q : 0 < m) (h : Radius s) (n : ℕ) :
    Close 1 (101/(m:ℝ)) (profile j m s n) (soft j m s n) := by
  have a := ramp_range p h.pos (show 0 ≤ (n:ℝ)/m by positivity)
  have b := ramp_range p h.pos (show 0 ≤ ((n+1:ℕ):ℝ)/m by positivity)
  have u := ramp_lipschitz p h.low ((n:ℝ)/m) ((n+1:ℕ)/m)
  rw [Nat.cast_add_one,← sub_div,show (n:ℝ)-(n+1) = -1 by ring,abs_div,
    abs_neg,abs_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← mul_div_assoc,mul_one] at u
  rw [Nat.cast_add_one] at b
  unfold soft profile
  rw [Nat.cast_add_one]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp u]

theorem agrees_delta {j : ℕ} {s : ℝ} (p : 0 < j) (h : Radius s) :
    agrees (fun m => delta (profile j m s)) (fun m => delta (soft j m s)) := by
  intro d
  refine ⟨2^d,2^d*101,fun m q y => ?_⟩
  have t (S : Finset (Fin d)) := profile_close p q h (∑ i ∈ S, y i)
  unfold delta
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact (t S).left
    · simp
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact (t S).right
    · simp
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (101:ℝ)/m) fun S _ => ?_).trans_eq ?_)
    · rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact (t S).gap
    · simp [mul_div_assoc]

theorem agrees_mark (i : Entry) :
    let f : ℕ → Stat := fun m _ y => Mark.multiplicity i univ (coords m y)
    agrees f f := by
  intro f d
  refine ⟨d+1,0,fun m _ y => ?_⟩
  have h : |f m d y| ≤ (d:ℝ)+1 := by
    unfold f Mark.multiplicity
    split
    · rw [abs_one];simp
    · rw [abs_of_nonneg (by positivity)]
      apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
      simp
  exact ⟨h,h,by simp⟩

theorem agrees_row {j : ℕ} (p : 0 < j) (i : Entry) :
    agrees (raw i j) (row i j) :=
  (agrees_mark i).mul ((agrees_delta p (radius_s i)).mul (agrees_delta p (radius_z i)))
end
end Explicit.Lattice.Rays
