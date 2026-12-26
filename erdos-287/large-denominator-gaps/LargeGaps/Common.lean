import LargeGaps.Inversion
namespace LargeGaps
open Finset
variable {α : Type*} [AddCommMonoid α]

theorem multiples (P d : ℕ) (hd : 0 < d) (f : ℕ → α) :
    (∑ i ∈ Icc 1 P, if d ∣ i then f i else 0) =
    ∑ j ∈ Icc 1 (P/d), f (d*j) := by
  rw [← sum_filter]
  symm
  apply sum_bij' (fun j _ => d*j) (fun i _ => i/d)
  · intro j hj
    obtain ⟨u,v⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd u,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp v⟩,dvd_mul_right ..⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨u,v⟩ := mem_Icc.mp a
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd u b) hd,Nat.div_le_div_right v⟩
  · intro j _
    exact Nat.mul_div_cancel_left _ hd
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intros; rfl

theorem common_divisors (P : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (∑ a ∈ Icc 1 P, ∑ b ∈ Icc 1 P, ∑ d ∈ (a.gcd b).divisors, f d a b) =
    ∑ d ∈ Icc 1 P, ∑ x ∈ Icc 1 (P/d), ∑ y ∈ Icc 1 (P/d), f d (d*x) (d*y) := by
  have form (a) (ha : a ∈ Icc 1 P) (b) :
      (∑ d ∈ (a.gcd b).divisors, f d a b) =
      ∑ d ∈ Icc 1 P, if d ∣ a then (if d ∣ b then f d a b else 0) else 0 := by
    obtain ⟨ap,up⟩ := mem_Icc.mp ha
    have gp := Nat.gcd_pos_of_pos_left b ap
    have eq : (a.gcd b).divisors = (Icc 1 P).filter (fun d => d ∣ a ∧ d ∣ b) := by
      ext d
      rw [Nat.mem_divisors,mem_filter,Nat.dvd_gcd_iff,mem_Icc]
      constructor
      · rintro ⟨⟨u,v⟩,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos u ap,(Nat.le_of_dvd ap u).trans up⟩,u,v⟩
      · exact fun h => ⟨h.2,gp.ne'⟩
    rw [eq,sum_filter]
    simp only [ite_and]
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b _ => form a ha b))]
  simp_rw [sum_comm (s := Icc 1 P) (f := fun b d =>
    if d ∣ _ then (if d ∣ b then f d _ b else 0) else 0)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have p := (mem_Icc.mp hd).1
  simp_rw [← ite_sum_zero, multiples P d p]
end LargeGaps
