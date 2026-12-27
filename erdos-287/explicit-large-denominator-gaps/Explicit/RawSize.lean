import Explicit.CommonClass
namespace Explicit.Geometry.Placement
open Finset
variable {k H K : ℕ} (S : Placement k K)
theorem points_bound (m : 26*k = H) : S.points.card ≤ H+1 := by
  unfold points Sieve.used
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact card_image_le.trans (by simp [Label,Vertex,m])

theorem point_size {n : ℕ} (t : n ∈ S.points) : n ≤ 2*K := by
  rcases mem_insert.mp t with rfl|t
  · exact Nat.zero_le _
  obtain ⟨a,_,rfl⟩ := mem_image.mp t
  exact (S.bounds a).2

theorem modulus_bound (m : 26*k = H) (g : 1 ≤ H) (b : 2 ≤ K) :
    S.modulus H ≤ (2*K)^(5*H^2) := by
  have t := S.points_bound m
  have v (a : ℕ) (ha : a ∈ S.points) :
      (∏ z ∈ S.points, max 1 (a-z)) ≤ (2*K)^S.points.card := by
    rw [← prod_const]
    refine prod_le_prod fun z _ => max_le (by omega) ((Nat.sub_le _ _).trans (S.point_size ?_))
    assumption
  have r := prod_le_prod v
  rw [prod_const,← pow_mul] at r
  refine (Nat.le_of_dvd (raw_pos H S.points) (Q_dvd _ _)).trans ?_
  unfold raw
  refine (Nat.mul_le_mul ((primorial_le_four_pow _).trans
    (Nat.pow_le_pow_left (show 4 ≤ 2*K by omega) _)) r).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  nlinarith [Nat.mul_le_mul t t]
end Explicit.Geometry.Placement
