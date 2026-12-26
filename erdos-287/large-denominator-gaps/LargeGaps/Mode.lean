import LargeGaps.FactorPhase
import LargeGaps.Direct
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def mode (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R : ℕ) (c : (m : ℕ) → ZMod (r*m))
    (m d l : ℕ) : ℂ :=
  if h : r*m ≠ 0 then
    letI : NeZero (r*m) := ⟨h⟩
    if d.Coprime (r*m) then
      term f b (N/((R:ℝ)*m*d)) ((d:ZMod (r*m))⁻¹*c m) (σ*l)
    else 0
  else 0

def twist (σ : ℤ) (r G : ℕ) (c : (m : ℕ) → ZMod (r*m)) (m : ℕ) :=
  (σ:ZMod (r*m))*c m*(G:ZMod (r*m))⁻¹

theorem twist_unit {σ : ℤ} {r G m : ℕ} {c : (m : ℕ) → ZMod (r*m)}
    (sign : σ = 1 ∨ σ = -1) (unit : IsUnit (c m)) (hp : G.Coprime (r*m)) :
    IsUnit (twist σ r G c m) := by
  have u : IsUnit (σ:ZMod (r*m)) := by rcases sign with rfl|rfl <;> simp
  have d := (ZMod.isUnit_iff_coprime ..).mpr hp
  exact (u.mul unit).mul ⟨⟨_,_,ZMod.inv_mul_of_unit _ d,ZMod.mul_inv_of_unit _ d⟩,rfl⟩

theorem mode_point (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R G : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (w u v : ℕ → ℂ) (m l x y : ℕ) (nz : r*m ≠ 0)
    (hp : G.Coprime (r*m)) :
    w m * (u x * v y * mode f b N σ r R c m (G*x*y) l) =
    direct f b (N/(R*G)) σ r (twist σ r G c) (fun m x => w m * u x)
      (fun _ => v) (m,l,x,y) := by
  let : NeZero (r*m) := ⟨nz⟩
  simp only [mode,direct,dite_eq_left nz,Nat.coprime_mul_iff_left]
  by_cases a : x.Coprime (r*m)
  · by_cases d : y.Coprime (r*m)
    · rw [ite_eq_left ⟨⟨hp,a⟩,d⟩,phase_product f b N R m G l x y σ (c m) u v hp a d]
      simp only [twist,residue,ite_eq_left a,ite_eq_left d]
      ring
    · simp [d,residue]
  · simp [a,residue]
end
end LargeGaps
