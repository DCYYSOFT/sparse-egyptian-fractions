import LargeGaps.FlagCounts
namespace LargeGaps.Route
open Finset Lines MeasureTheory
open scoped SchwartzMap
noncomputable section
variable {ι κ : Type*} {L : Lines ι} {w c P m N T : ℕ} {S : Finset (Above w)}
  (D : Route L κ w c) (f : S → Pick κ)

def inCycle (ψ : 𝓢(ℝ,ℂ)) (N T : ℕ) :=
  ∀ n : ℤ, ψ (n/(N:ℝ)) ≠ 0 → 0 < n ∧ n ≤ T

theorem flag_ap (hm : m ∈ D.routes f P) (d : ℕ) (ψ : 𝓢(ℝ,ℂ)) (h : inCycle ψ N T) :
    ∑ n ∈ Ioc 0 T, D.flag f n m d * ψ ((n:ℝ)/N) =
      apSum ψ (L.A D.i) (pathMod f*m) d (L.B D.i) (D.residue f m) N := by
  let g := fun n : ℤ =>
    if ((pathMod f*m:ℕ):ℤ) ∣ n-D.residue f m ∧ (d:ℤ) ∣ (L.A D.i:ℤ)*n+L.B D.i then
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
  rw [D.flag_cast f hm]
  simp only [g,Int.cast_natCast,ite_mul,one_mul,zero_mul]
end
end LargeGaps.Route
