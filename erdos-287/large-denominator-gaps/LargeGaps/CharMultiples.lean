import LargeGaps.CharSieve
namespace LargeGaps
open Finset
noncomputable section

theorem sum_multiples {d : ℕ} (dp : 0 < d) (a b : ℕ) (z : ℕ → ℂ) :
    (∑ n ∈ Ioc a b with d ∣ n, z n) = ∑ k ∈ Ioc (a/d) (b/d), z (d*k) := by
  symm
  apply sum_bij (fun k _ => d*k)
  · intro k hk
    obtain ⟨p,u⟩ := mem_Ioc.mp hk
    rw [Nat.div_lt_iff_lt_mul dp] at p
    rw [Nat.le_div_iff_mul_le dp] at u
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by rw [mul_comm]; exact ⟨p,u⟩),dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left dp h
  · intro n hn
    obtain ⟨h,k,rfl⟩ := mem_filter.mp hn
    exact ⟨k,mem_Ioc.mpr (by rw [Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp,mul_comm k]; exact mem_Ioc.mp h),rfl⟩
  · intros; rfl

theorem char_multiples {q d : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1)
    (dp : 0 < d) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b with d ∣ n, χ (n:ZMod q)‖ ≤ 2*q := by
  rw [sum_multiples dp]
  simp only [Nat.cast_mul,map_mul,← mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (char_interval h _ _)

theorem char_odd_multiples {q d : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1)
    (dp : 0 < d) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b with n ≡ 1 [MOD 2] ∧ d ∣ n, χ (n:ZMod q)‖ ≤ 4*q := by
  have eq : (Ioc a b).filter (fun n => n ≡ 1 [MOD 2] ∧ d ∣ n) =
      ((Ioc a b).filter (fun n => d ∣ n)).filter (fun n => ¬ 2 ∣ n) := by
    ext n
    have o : n ≡ 1 [MOD 2] ↔ ¬ 2 ∣ n := by change n%2 = 1 ↔ ¬ 2 ∣ n; omega
    simp only [mem_filter,o]; tauto
  rw [eq,← sub_eq_of_eq_add' (sum_filter_add_sum_filter_not _ (fun n : ℕ => 2 ∣ n)
    (fun n => χ (n:ZMod q))).symm,filter_filter]
  simp only [← Nat.lcm_dvd_iff]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (char_multiples h dp a b) (char_multiples h (Nat.lcm_pos dp (by decide : 0 < 2)) a b)).trans
    (by linarith)
end
end LargeGaps
