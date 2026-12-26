import LargeGaps.Moments
namespace LargeGaps
open Finset

/-- Fold the two arcs next to the least occupied group into the same interval.
A collision gives two occupied groups exactly g-m apart. -/
theorem edge {m g : ℕ} (hg : 2*m ≤ g) (hm : 0 < m)
    (S : Finset ℕ) (labels : ∀ x ∈ S, x < g) (many : m < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x + m ≤ y ∧ y + m ≤ x + g := by
  obtain ⟨a,ha,first⟩ := S.exists_min_image id (card_pos.mp (hm.trans many))
  change ∀ x ∈ S, a ≤ x at first
  by_contra! none
  let f (x : ℕ) := if x < a + m then x-a else x+m-(a+g)
  have sides (x) (hx : x ∈ S) : a ≤ x ∧ x < g ∧ (x < a+m ∨ a+g < x+m) := by
    have e := none a ha x hx
    exact ⟨first x hx,labels x hx, by omega⟩
  have h : S.card ≤ (range m).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have := sides x hx
      apply mem_range.mpr
      unfold f
      split <;> omega
    · intro x hx y hy e
      have a1 := sides x hx
      have a2 := sides y hy
      have a3 := none x hx y hy
      have a4 := none y hy x hx
      unfold f at e
      split_ifs at e <;> omega
  exact many.not_ge (by simpa using h)

theorem adjacency {ki kj G D Pi Pj u Fi Fj : ℕ}
    (hi : Pi * Fi = ki*u+1) (hj : Pj * Fj = kj*u+1)
    (di : D ∣ Pi) (dj : D ∣ Pj) (gi : G ∣ ki) (gj : G ∣ kj)
    (gap : kj = ki + G*D) (pos : 0 < G*D) :
    kj/G * (Pi/D) * Fi = ki/G * (Pj/D) * Fj + 1 := by
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = (G*(kj/G)) * (D*(Pi/D)) * Fi := by ring
    _ = kj * (ki*u+1) := by rw [Nat.mul_div_cancel' gj,Nat.mul_div_cancel' di,mul_assoc,hi]
    _ = ki * (kj*u+1) + G*D := by rw [gap]; ring
    _ = (G*(ki/G)) * (D*(Pj/D)) * Fj + G*D := by
      rw [Nat.mul_div_cancel' gi,Nat.mul_div_cancel' dj,mul_assoc,hj]
    _ = _ := by ring
end LargeGaps
