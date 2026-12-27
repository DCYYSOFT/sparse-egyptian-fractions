import Explicit.Mass
import Explicit.AllResidues
namespace Explicit.Sieve
open Finset
noncomputable section
variable {T : Finset ℕ} {H p : ℕ}
def banned (T : Finset ℕ) (i : ℕ) := T.image (fun n => n%i)

theorem event_value {i : ℕ} (_h : 0 < i) (T : Finset ℕ) (n : ℕ) :
    events (banned T) n i = if n%i ∈ banned T i then 1 else 0 := by
  have t : ∀ a ∈ banned T i, hit i a n = if a = n%i then (1:ℝ) else 0 := by
    intro a m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    simp only [hit,Nat.ModEq,Nat.mod_mod,eq_comm]
  rw [events,sum_congr rfl t,sum_ite_eq']

theorem event_bound {i : ℕ} (h : 0 < i) (T : Finset ℕ) (n : ℕ) :
    0 ≤ events (banned T) n i ∧ events (banned T) n i ≤ 1 := by
  rw [event_value h]; split <;> norm_num

theorem density_bound {i : ℕ} (m : i ∈ support H p T) (h : T.card ≤ H) :
    0 ≤ density (banned T) i ∧ density (banned T) i ≤ 1/2 := by
  have q := (mem_filter.mp m).2
  have a : 2*(banned T i).card ≤ i := (Nat.mul_le_mul_left 2
    (card_image_le.trans h)).trans q.1.le
  have b : (0:ℝ) < i := by exact_mod_cast q.2.pos
  unfold density
  refine ⟨by positivity,(div_le_iff₀ b).mpr ?_⟩
  have t : 2*((banned T i).card:ℝ) ≤ i := by exact_mod_cast a
  linarith

theorem total_density (p : ℕ) (h : 1000 ≤ H) (l : 1000 ≤ Real.log H) (c : T.card ≤ H)
    (b : ∀ n ∈ T, n ≤ 2*H^(54*H)) :
    ∑ i ∈ support H p T, density (banned T) i ≤ 2*H := by
  have a := mul_le_mul_of_nonneg_right (support_mass p h l c b) (Nat.cast_nonneg H)
  unfold mass at a
  rw [sum_mul] at a
  refine le_trans (sum_le_sum ?_) a
  intro i _
  rw [density,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans c)) (by positivity)
end
end Explicit.Sieve
