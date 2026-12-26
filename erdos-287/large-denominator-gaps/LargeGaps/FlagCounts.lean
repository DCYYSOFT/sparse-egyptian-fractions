import LargeGaps.PassageClass
namespace LargeGaps.Route
open Finset Lines MeasureTheory
open scoped SchwartzMap Classical
noncomputable section
variable {ι κ : Type*} {L : Lines ι} {w c P m d N T : ℕ} {S : Finset (Above w)}
  (D : Route L κ w c) (f : S → Pick κ)

theorem flag_cycle (hm : m ∈ D.routes f P) (hd : 0 < d) (period : pathMod f*m*d ∣ T) :
    ∑ n ∈ Ioc 0 T, D.flag f n m d = if d.Coprime (L.A D.i*pathMod f*m)
      then ((T/((pathMod f:ℝ)*m*d):ℝ):ℂ) else 0 := by
  have mp := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h := congrArg Complex.ofReal (final_cycle (D.residue_unit f hm)
    (Nat.mul_pos (path_pos f) mp) hd period)
  simp_rw [D.flag_on f hm]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_assoc (L.A D.i)]
  simpa only [Nat.cast_mul,Complex.ofReal_natCast,apply_ite,Complex.ofReal_zero] using h

theorem flag_main (hm : m ∈ D.routes f P) (hd : 0 < d) (period : pathMod f*m*d ∣ T)
    (tp : 0 < T) (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) :
    (∑ n ∈ Ioc 0 T, D.flag f n m d) * ((N:ℂ)/T * ∫ x : ℝ, ψ x) =
      mainTerm ψ N (L.A D.i) (pathMod f) m d := by
  rw [D.flag_cycle f hm hd period,mainTerm]
  split
  · rw [Complex.ofReal_div,Complex.ofReal_natCast]
    simp only [Complex.ofReal_div,Complex.ofReal_natCast]
    have t : (T:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
    simp only [div_eq_mul_inv]
    linear_combination (N:ℂ) * (((pathMod f:ℝ)*m*d:ℝ):ℂ)⁻¹ * (∫ x : ℝ, ψ x) * (mul_inv_cancel₀ t)
  · rw [zero_mul]

theorem flag_cast (hm : m ∈ D.routes f P) (d n : ℕ) :
    D.flag f n m d =
      if ((pathMod f*m:ℕ):ℤ) ∣ (n:ℤ)-D.residue f m ∧
        (d:ℤ) ∣ (L.A D.i:ℤ)*n+L.B D.i then 1 else 0 := by
  rw [D.flag_on f hm]
  have h : n ≡ D.residue f m [MOD pathMod f*m] ↔
      ((pathMod f*m:ℕ):ℤ) ∣ (n:ℤ)-D.residue f m := Nat.ModEq.comm.trans Nat.modEq_iff_dvd
  simp only [h,← Int.natCast_mul,← Int.natCast_add,Int.natCast_dvd_natCast]
end
end LargeGaps.Route
