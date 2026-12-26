import LargeGaps.ResidueSum
import LargeGaps.ShortPeriod
namespace LargeGaps
open scoped SchwartzMap

theorem inverse_split {q : ℕ} (g x y : ZMod q) (a : IsUnit g) (b : IsUnit x) (c : IsUnit y) :
    (g*x*y)⁻¹ = g⁻¹*x⁻¹*y⁻¹ := by
  apply ((a.mul b).mul c).mul_right_inj.mp
  rw [ZMod.mul_inv_of_unit _ ((a.mul b).mul c)]
  symm
  calc
    _ = (g*g⁻¹)*(x*x⁻¹)*(y*y⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit _ a,ZMod.mul_inv_of_unit _ b,
      ZMod.mul_inv_of_unit _ c,one_mul,one_mul]

theorem phase_product {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) (b N : ℝ)
    (R m G l x y : ℕ) (σ : ℤ) (c : ZMod q) (u v : ℕ → ℂ)
    (g : G.Coprime q) (a : x.Coprime q) (h : y.Coprime q) :
    u x * v y * term f b (N/((R:ℝ)*m*(G*x*y:ℕ)))
      (((G*x*y:ℕ):ZMod q)⁻¹*c) (σ*l) =
    residue f b (N/(R*G)) σ m ((σ:ZMod q)*c*(G:ZMod q)⁻¹) u v l x y := by
  have eq : N/((R:ℝ)*m*(G*x*y:ℕ)) = N/(R*G)/(m*x:ℝ)/y := by
    push_cast
    rw [div_div,div_div]
    congr 1
    ring
  unfold residue term amp mult
  rw [ite_eq_left a,ite_eq_left h,eq]
  push_cast
  rw [inverse_split _ _ _ ((ZMod.isUnit_iff_coprime ..).mpr g)
    ((ZMod.isUnit_iff_coprime ..).mpr a) ((ZMod.isUnit_iff_coprime ..).mpr h)]
  rw [show (σ:ℝ)*l*(N/(R*G)/(m*x:ℝ)/y) = (σ:ℝ)*l*(N/(R*G)/(m*x:ℝ))/y by ring,
    show (σ:ZMod q)*l*((G:ZMod q)⁻¹*(x:ZMod q)⁻¹*(y:ZMod q)⁻¹*c) =
      (σ:ZMod q)*c*(G:ZMod q)⁻¹*l*(x:ZMod q)⁻¹*(y:ZMod q)⁻¹ by ring]
  ring
end LargeGaps
