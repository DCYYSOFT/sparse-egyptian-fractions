import LargeGaps.CountAP
import LargeGaps.Mode
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def mainTerm (f : 𝓢(ℝ, ℂ)) (N A R m d : ℕ) : ℂ :=
  if d.Coprime (A*R*m) then ((N/((R:ℝ)*m*d):ℝ):ℂ) * ∫ x : ℝ, f x else 0

def signedSum (f : 𝓢(ℝ, ℂ)) (N A R : ℕ) (B : ℤ)
    (c : (m : ℕ) → ZMod (A*R*m)) (σ : ℤ) (m d : ℕ) :=
  ∑ l ∈ Icc 1 (N^4), mode f (B/((A:ℝ)*N)) N σ (A*R) R c m d l

theorem count_mode (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N A R m d : ℕ), 0 < N → 0 < A → 0 < R → 0 < m → 0 < d →
    R*m*d ≤ N^2 → ∀ (B n₀ : ℤ), |(-2*Real.pi)*(B/((A:ℝ)*N))| ≤ 1 →
    ∀ c : (j : ℕ) → ZMod (A*R*j), c m = A*n₀+B → IsUnit (c m) →
    ‖apSum f A (R*m) d B n₀ N - (mainTerm f N A R m d +
      signedSum f N A R B c 1 m d + signedSum f N A R B c (-1) m d)‖ ≤ C/(N:ℝ)^29 := by
  obtain ⟨C,hc,h⟩ := count_ap f
  refine ⟨C,hc,fun N A R m d np ap rp mp dp size B n₀ hb c ec unit => ?_⟩
  have nz : A*R*m ≠ 0 := by positivity
  let : NeZero (A*R*m) := ⟨nz⟩
  have e := h A (R*m) d (A*R*m) (mul_assoc ..) dp B n₀ N np size hb (c m) ec unit
  by_cases hd : d.Coprime (A*R*m)
  · simpa only [mainTerm,signedSum,mode,dite_eq_left nz,ite_eq_left hd,Nat.cast_mul] using e
  · simpa only [mainTerm,signedSum,mode,dite_eq_left nz,ite_eq_right hd,sum_const_zero,
      add_zero] using e
end
end LargeGaps
