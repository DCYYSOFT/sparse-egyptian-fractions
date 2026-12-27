import Explicit.LongResidue
import LargeGaps.FourSum
namespace Explicit.Design
open Geometry LargeGaps Finset
open scoped Classical SchwartzMap
noncomputable section
variable {k H p q B m P d N T : ℕ} (D : Design k H p) (e : Order k H 2) (i j : Fin 2)
variable (f : D.PathIndex B q)
def pathFlag (n m d : ℕ) : ℂ :=
  if (D.longPass e i f n ∧ m ∣ D.F n (e (.inr i))) ∧ d ∣ D.F n (e (.inr j)) ∧ m.Coprime q then 1 else 0

theorem flag_off (hm : m ∈ Icc 1 (P^2)) (no : m ∉ D.routesLong e i f P) (d n : ℕ) :
    D.pathFlag e i j f n m d = 0 := by
  exact ite_eq_right fun h => no (mem_filter.mpr ⟨hm,h.2.2,n,h.1⟩)

variable (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus) (ne : j ≠ i)
include v u
theorem flag_on (hm : m ∈ D.routesLong e i f P) (d n : ℕ) :
    D.pathFlag e i j f n m d = if n ≡ D.residueLong e i f m [MOD D.pathBase f*m] ∧
      d ∣ D.S.slope (e (.inr j))*n+D.S.value D.r (e (.inr j)) then 1 else 0 := by
  have co : m.Coprime q := (D.residue_long e i f hm).1
  simp only [pathFlag,D.residue_class e i f v u hm]
  apply if_congr _ rfl rfl
  exact and_congr_right fun _ => ⟨fun b => b.1,fun b => ⟨b,co⟩⟩

theorem flag_cast (hm : m ∈ D.routesLong e i f P) (d n : ℕ) :
    D.pathFlag e i j f n m d =
      if ((D.pathBase f*m:ℕ):ℤ) ∣ (n:ℤ)-D.residueLong e i f m ∧
        (d:ℤ) ∣ (D.S.slope (e (.inr j)):ℤ)*n+D.S.value D.r (e (.inr j)) then 1 else 0 := by
  rw [D.flag_on e i j f v u hm]
  have h : n ≡ D.residueLong e i f m [MOD D.pathBase f*m] ↔
      ((D.pathBase f*m:ℕ):ℤ) ∣ (n:ℤ)-D.residueLong e i f m := Nat.ModEq.comm.trans Nat.modEq_iff_dvd
  simp only [h,← Int.natCast_mul,← Int.natCast_add,Int.natCast_dvd_natCast]
theorem flag_ap (hm : m ∈ D.routesLong e i f P) (d : ℕ) (ψ : 𝓢(ℝ,ℂ)) (h : Route.inCycle ψ N T) :
    ∑ n ∈ Ioc 0 T, D.pathFlag e i j f n m d * ψ ((n:ℝ)/N) =
      apSum ψ (D.S.slope (e (.inr j))) (D.pathBase f*m) d (D.S.value D.r (e (.inr j))) (D.residueLong e i f m) N := by
  let g := fun n : ℤ =>
    if ((D.pathBase f*m:ℕ):ℤ) ∣ n-D.residueLong e i f m ∧ (d:ℤ) ∣ (D.S.slope (e (.inr j)):ℤ)*n+D.S.value D.r (e (.inr j)) then
      ψ (n/(N:ℝ)) else 0
  have z : ∀ n ∉ (Ioc 0 T).image (fun k : ℕ => (k:ℤ)), g n = 0 := by
    intro n hn
    unfold g
    split
    · by_contra nz
      obtain ⟨p,u⟩ := h n nz
      exact hn (mem_image.mpr ⟨n.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩)
    · rfl
  change _ = ∑' n : ℤ, g n
  rw [tsum_eq_sum z,sum_image (by exact_mod_cast (Nat.cast_injective (R := ℤ)).injOn)]
  apply sum_congr rfl
  intro n _
  rw [D.flag_cast e i j f v u hm]
  simp only [g,Int.cast_natCast,ite_mul,one_mul,zero_mul]
include ne
theorem flag_cycle (hm : m ∈ D.routesLong e i f P) (hd : 0 < d) (period : D.pathBase f*m*d ∣ T) :
    ∑ n ∈ Ioc 0 T, D.pathFlag e i j f n m d = if d.Coprime (D.S.slope (e (.inr j))*D.pathBase f*m)
      then ((T/((D.pathBase f:ℝ)*m*d):ℝ):ℂ) else 0 := by
  have mp := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h := congrArg Complex.ofReal (final_cycle (D.residue_clean e i f j ne hm)
    (Nat.mul_pos (D.path_pos f v) mp) hd period)
  simp_rw [D.flag_on e i j f v u hm]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_assoc (D.S.slope (e (.inr j)))]
  simpa only [Nat.cast_mul,Complex.ofReal_natCast,apply_ite,Complex.ofReal_zero] using h
theorem flag_main (hm : m ∈ D.routesLong e i f P) (hd : 0 < d) (period : D.pathBase f*m*d ∣ T)
    (tp : 0 < T) (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) :
    (∑ n ∈ Ioc 0 T, D.pathFlag e i j f n m d) * ((N:ℂ)/T * ∫ x : ℝ, ψ x) =
      mainTerm ψ N (D.S.slope (e (.inr j))) (D.pathBase f) m d := by
  rw [D.flag_cycle e i j f v u ne hm hd period,mainTerm]
  split
  · rw [Complex.ofReal_div,Complex.ofReal_natCast]
    simp only [Complex.ofReal_div,Complex.ofReal_natCast]
    have t : (T:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
    simp only [div_eq_mul_inv]
    linear_combination (N:ℂ) * (((D.pathBase f:ℝ)*m*d:ℝ):ℂ)⁻¹ * (∫ x : ℝ, ψ x) * (mul_inv_cancel₀ t)
  · rw [zero_mul]
end
end Explicit.Design
