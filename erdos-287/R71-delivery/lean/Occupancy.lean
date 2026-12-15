import Foundation
open Finset

namespace E287
noncomputable section

variable {Ω : Type} (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ℕ → ℝ)

def mass := ∑ n ∈ s, w n
def first := ∑ n ∈ s, w n * ∑ g ∈ range 26, X n g
def second := ∑ n ∈ s, w n * ∑ g ∈ range 26, (X n g)^2
def occupied (n : Ω) := (range 26).filter (fun g => 0 < X n g)

/-- No integrality assumption on the nonnegative group counts is needed. -/
theorem seven_bound (hw : ∀ n ∈ s, 0 ≤ w n) (hx : ∀ n ∈ s, ∀ g < 26, 0 ≤ X n g)
    (hz : 0 < mass s w) (h7 : ∀ n ∈ s, (occupied X n).card ≤ 7) :
    first s w X ^ 2 ≤ 7 * mass s w * second s w X := by
  have quad (t : ℝ) : 2*t*first s w X ≤ second s w X + 7*t^2*mass s w := by
    unfold first second mass
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have subt : (∑ g ∈ range 26, (2*t*X n g - (X n g)^2)) ≤ 7*t^2 := by
      calc
        _ ≤ ∑ g ∈ range 26, if 0 < X n g then t^2 else (0:ℝ) := by
          refine sum_le_sum fun g hg => ?_
          have := hx n hn g (mem_range.mp hg)
          split
          · nlinarith [sq_nonneg (X n g - t)]
          · rw [show X n g = 0 by linarith]; simp
        _ = ((occupied X n).card:ℝ) * t^2 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h7 n hn) (sq_nonneg _)
    rw [sum_sub_distrib, ← mul_sum] at subt
    linarith only [mul_le_mul_of_nonneg_left subt (hw n hn)]
  have h := quad (first s w X / (7 * mass s w))
  field_simp at h
  nlinarith only [h]

theorem occupancy_constant :
    26 * (1 + (1:ℝ)/10^5) / (1204*(1-1/10^5)*(1-1/10^7)) +
    (2/(541698/10^6)+3/10^4+1/10^5)*(1+1/10^5)*(1+1/10^7) /
    ((1-1/10^5)^2*(1-1/10^7)^2) < 3714111119030626/10^15 ∧
    (3714111119030626:ℝ)/10^15 < 26/7 := by norm_num

private theorem moment_algebra {Z B R a b c T U : ℝ}
    (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hT : 1204 ≤ T) (hU : 0 < U) (h1 : Z ≤ b*U) (h2 : a*T*U ≤ B)
    (h3 : R ≤ B+c*T^2*U) (num : 7*(b*a/1204 + b*c) < a^2) :
    7*Z*R < B^2 := by
  have ht : 0 < T := by linarith
  have hp : 0 < B := lt_of_lt_of_le (by positivity) h2
  have left : 1204*a*Z ≤ b*B := by
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1204*a by positivity)
    have h5 := mul_le_mul_of_nonneg_right hT (show 0 ≤ a*b*U by positivity)
    linarith only [h4,h5,mul_le_mul_of_nonneg_left h2 hb.le]
  have l' := mul_le_mul_of_nonneg_right left (show 0 ≤ a*B by positivity)
  have r' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a^2*c*T^2*U by positivity)
  have sq := mul_self_le_mul_self (by positivity) h2
  have r'' := mul_le_mul_of_nonneg_left sq (show 0 ≤ b*c by positivity)
  have tot : a^2*(7*Z*R) < a^2*B^2 := by
    linarith only [l', r', r'',mul_le_mul_of_nonneg_left h3 (show 0 ≤ 7*a^2*Z by positivity),
      mul_lt_mul_of_pos_right num (show 0 < B^2 by positivity)]
  exact lt_of_mul_lt_mul_left tot (sq_nonneg _)

/-- The three moment hypotheses are the interface to the analytic part. -/
theorem eight_groups {T U : ℝ} (hw : ∀ n ∈ s, 0 ≤ w n)
    (hx : ∀ n ∈ s, ∀ g < 26, 0 ≤ X n g)
    (ht : 1204 ≤ T) (hu : 0 < U)
    (h0 : 0 < mass s w) (h1 : mass s w ≤ (1+1/10^5)*U)
    (h2 : (1-1/10^5)*(1-1/10^7)*T*U ≤ first s w X)
    (h3 : second s w X ≤ first s w X +
      ((2/(541698/10^6)+3/10^4+1/10^5)*(1+1/10^7)/26)*T^2*U) :
    ∃ n ∈ s, 8 ≤ (occupied X n).card := by
  have h := moment_algebra h0 (by norm_num) (by norm_num) (by norm_num)
    ht hu h1 h2 h3 (by norm_num)
  by_contra bad
  apply (not_le_of_gt h)
  apply seven_bound s w X hw hx h0
  intro n hn
  by_contra! large
  exact bad ⟨n,hn,large⟩

/-- All 26 positions are allowed, including both ends of the interval. -/
theorem group_pair (A : Finset ℕ) (ha : A ⊆ range 26) (h8 : 8 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i+7 ≤ j ∧ j ≤ i+19 := by
  by_contra! gap
  obtain ⟨m, hm, least⟩ := exists_min_image A (fun x => x) (card_pos.mp (by omega))
  let f := fun x : ℕ => if x ≤ m+6 then x+26 else x
  obtain ⟨u, hu, lo⟩ := exists_min_image A f ⟨m,hm⟩
  have width (x : ℕ) (hx : x ∈ A) : f x - f u < 7 := by
    have a := mem_range.mp (ha hx)
    have b := mem_range.mp (ha hu)
    have c := least x hx
    have d := least u hu
    have e := gap m hm x hx
    have g := gap m hm u hu
    have h := gap x hx u hu
    have i := gap u hu x hx
    dsimp [f]
    split_ifs <;> omega
  have hh : A.card ≤ (range 7).card := by
    refine card_le_card_of_injOn (fun x => f x - f u) (fun x hx => mem_range.mpr (width x hx)) ?_
    intro x hx y hy he
    have a := mem_range.mp (ha hx)
    have b := mem_range.mp (ha hy)
    have hc := lo x hx
    have hd := lo y hy
    have h : f x = f y := by dsimp at he; omega
    unfold f at h
    split_ifs at h <;> omega
  simp only [card_range] at hh
  omega

end
end E287
