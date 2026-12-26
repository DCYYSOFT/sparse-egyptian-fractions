import LargeGaps.ProbeAP
namespace LargeGaps
open Finset
open scoped Classical SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N A B X : ℕ}

theorem probe_line (w : WindowRange ψ N X) (ap : 0 < A) (b : B^2 ≤ X) (q y : ℕ) :
    (∑ n ∈ Ioc 0 X with (A*n+B).Prime ∧ n ≡ y [MOD q], primeKernel ψ N (A*n+B)) =
    probeAP ψ N X (A*q) (A*y+B) := by
  let S := (Ioc 0 X).filter (fun n => (A*n+B).Prime ∧ n ≡ y [MOD q])
  let T := (Ioc 0 X).filter (fun n => n.Prime ∧ n ≡ A*y+B [MOD A*q])
  rw [probeAP,← sum_filter,filter_filter]
  have eq : (S.filter (fun n => A*n+B ≤ X)).image (fun n => A*n+B) =
      T.filter (fun n => B < n) := by
    ext n
    simp only [S,T,mem_image,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨z,⟨⟨⟨zp,_⟩,pr,m⟩,l⟩,rfl⟩
      exact ⟨⟨⟨pr.pos,l⟩,pr,(m.mul_left' A).add_right B⟩,by nlinarith⟩
    rintro ⟨⟨⟨_,l⟩,pr,m⟩,a⟩
    have d : n-B ≡ A*y [MOD A*q] := by
      apply Nat.ModEq.add_right_cancel' B
      rw [Nat.sub_add_cancel a.le]
      exact m
    have u : A ∣ n-B := Nat.modEq_zero_iff_dvd.mp
      ((d.of_dvd (dvd_mul_right A q)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right A y)))
    obtain ⟨z,hz⟩ := u
    have e : A*z+B = n := by rw [← hz,Nat.sub_add_cancel a.le]
    rw [hz] at d
    refine ⟨z,⟨⟨⟨?_,?_⟩,e.symm ▸ pr,Nat.ModEq.mul_left_cancel' ap.ne' d⟩,e.symm ▸ l⟩,e⟩
    · by_contra! k
      simp [Nat.eq_zero_of_le_zero k] at e
      omega
    · nlinarith
  calc
    _ = ∑ n ∈ S.filter (fun n => A*n+B ≤ X), primeKernel ψ N (A*n+B) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n m z
      rw [primeKernel,w.closed _ (lt_of_not_ge (fun l => z (mem_filter.mpr ⟨m,l⟩))),zero_mul]
    _ = ∑ n ∈ T.filter (fun n => B < n), primeKernel ψ N n := by
      rw [← eq,sum_image]
      exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ap (Nat.add_right_cancel h)
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro n m z
      have l := le_of_not_gt (fun h => z (mem_filter.mpr ⟨m,h⟩))
      rw [primeKernel,w.low n ((Nat.pow_le_pow_left l _).trans b)
        (mem_Ioc.mp (mem_filter.mp m).1).1,zero_mul]
end
end LargeGaps
