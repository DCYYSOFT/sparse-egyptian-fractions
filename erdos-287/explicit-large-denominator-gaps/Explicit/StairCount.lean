import Explicit.Primitive
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

theorem sorted_line {f g : ℤ → ℝ} (h : primitive f g) (z : ∀ t, t < 0 → g t = 0)
    {A B C : ℤ} (u : A ≤ 0) (v : C ≤ B) (w : 0 ≤ C) :
    lineSum C (lineSum B f) A = g (A+B+C)-g (A+B-C-2) := by
  rw [two_line h _ _ _ (by omega) w,z (A-B-2+C) (by omega),
    z (A-B-2-C-2) (by omega),sub_zero,sub_zero]

theorem stairs_diff (x C : ℤ) (k : ℕ) (h : (k:ℤ) < C) :
    stairs (x-2-2*k)-stairs (x-2*C-2) =
      if x%2 = 0 then ((min C (x/2)-k).toNat:ℝ) else 0 := by
  have u : (x-2-2*k)%2 = x%2 := by omega
  have v : (x-2*C-2)%2 = x%2 := by omega
  by_cases r : x%2 = 0
  · rw [ite_eq_left r]
    by_cases e : x-2-2*k < 0
    · rw [stairs,stairs,ite_eq_left e,ite_eq_left (by omega : x-2*C-2 < 0),
        show (min C (x/2)-k).toNat = 0 by omega,sub_zero,Nat.cast_zero]
    have a : ((min C (x/2)-k).toNat:ℝ) = ((min C (x/2)-k:ℤ):ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ min C (x/2)-k)
    rw [a,stairs,stairs,ite_eq_right e,ite_eq_left (u.trans r)]
    split
    next t =>
      have b : 2*(min C (x/2)-k:ℤ) = x-2*k := by omega
      have c : 2*((min C (x/2)-k:ℤ):ℝ) = x-2*k := by exact_mod_cast b
      push_cast at *
      linarith
    next t =>
      rw [ite_eq_left (v.trans r),min_eq_left (by omega : C ≤ x/2)]
      push_cast
      ring
  · simp only [stairs,u,v,ite_eq_right r,ite_self,sub_zero]

theorem spike_count {A B C : ℤ} (u : A ≤ 0) (v : C ≤ B) (k : ℕ) (p : (k:ℤ) < C) :
    lineSum (C-1-k) (lineSum (B-1-k) spike) A =
      if (A+B+C)%2 = 0 then ((min C ((A+B+C)/2)-k).toNat:ℝ) else 0 := by
  rw [sorted_line spike_primitive (fun t l => by rw [stairs,ite_eq_left l]) u
    (by omega : C-1-k ≤ B-1-k) (by omega),
    show A+(B-1-k)+(C-1-k) = A+B+C-2-2*k by ring,
    show A+(B-1-k)-(C-1-k)-2 = A+B+C-2*C-2 by ring]
  exact stairs_diff _ _ _ p
end
end Explicit.Lattice.Rays
