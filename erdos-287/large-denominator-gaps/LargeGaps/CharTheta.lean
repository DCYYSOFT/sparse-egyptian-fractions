import LargeGaps.PrimeProbe
namespace LargeGaps.PrimitiveChar
open Finset Filter
open scoped Topology
noncomputable section

def theta (x : PrimitiveChar) (N : ℕ) :=
  ∑ n ∈ Ioc 0 N with n.Prime, (Real.log n:ℂ)*x.val n

theorem theta_classes (x : PrimitiveChar) (N : ℕ) [NeZero x.q] :
    x.theta N = ∑ r : ZMod x.q, (thetaAP x.q r.val N:ℂ)*x.χ r := by
  rw [theta,← sum_fiberwise _ (fun n : ℕ => (n:ZMod x.q))]
  apply sum_congr rfl
  intro r _
  have eq : ((Ioc 0 N).filter Nat.Prime).filter (fun n : ℕ => (n:ZMod x.q) = r) =
      (Icc 0 ⌊(N:ℝ)⌋₊).filter (fun n => n ≡ r.val [MOD x.q] ∧ n.Prime) := by
    ext n
    rw [Nat.floor_natCast]
    simp only [mem_filter,mem_Ioc,mem_Icc,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    exact ⟨fun ⟨⟨⟨_,u⟩,p⟩,e⟩ => ⟨⟨Nat.zero_le _,u⟩,e,p⟩,
      fun ⟨⟨_,u⟩,e,p⟩ => ⟨⟨⟨p.pos,u⟩,p⟩,e⟩⟩
  rw [thetaAP,Complex.ofReal_sum,sum_mul,← eq]
  exact sum_congr rfl fun n m => by rw [val,(mem_filter.mp m).2]

theorem theta_zero (x : PrimitiveChar) (ne : x.χ ≠ 1) :
    Tendsto (fun N : ℕ => x.theta N / (N:ℂ)) atTop (𝓝 0) := by
  have : NeZero x.q := ⟨x.pos.ne'⟩
  have u (r : ZMod x.q) (_ : r ∈ univ) :
      Tendsto (fun N : ℕ => (thetaAP x.q r.val N:ℂ)*x.χ r / N) atTop
        (𝓝 (((x.q.totient:ℂ)⁻¹)*x.χ r)) := by
    by_cases h : r.val.Coprime x.q
    · have a := (fixed_theta h).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have b := (Complex.continuous_ofReal.continuousAt.tendsto.comp a).mul_const (x.χ r)
      simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_inv,
        div_mul_eq_mul_div] using b
    have z : x.χ r = 0 := x.χ.map_nonunit (by
      intro p
      exact h ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact p)))
    simp [z]
  have e := tendsto_finsetSum univ u
  rw [← mul_sum,MulChar.sum_eq_zero_of_ne_one ne,mul_zero] at e
  simpa only [theta_classes,sum_div] using e
end
end LargeGaps.PrimitiveChar
