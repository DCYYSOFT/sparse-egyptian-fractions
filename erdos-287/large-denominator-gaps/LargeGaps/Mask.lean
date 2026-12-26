import LargeGaps.Centered
namespace LargeGaps
open Finset Lines
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {w N p : ℕ} {S : Finset (Above w)}
    {H : (ι → ℝ) → ℝ} {s K : ℝ}

def dropPrime (N p : ℕ) (H : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  if ∃ d : ι → ℕ, (∀ i, 0 < d i) ∧ p ∣ ∏ i, d i ∧
    (∀ i, (Real.log N)⁻¹*Real.log (d i) = x i) then 0 else H x

theorem mask_bound (N p : ℕ) (hk : 0 ≤ K) (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K) :
    ∀ r, (∀ i, 0 ≤ r i) → |dropPrime N p H r| ≤ K := by
  intro r hr
  unfold dropPrime
  split
  · simpa using hk
  · exact h r hr

theorem mask_narrow (N p : ℕ) (h : narrow H s) : narrow (dropPrime N p H) s := by
  intro r hr nz
  exact h r hr (fun e => nz (by simp [dropPrime,e]))

theorem mask_eval (hn : 1 < N) (p : ℕ) (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    realCoeff (dropPrime N p H) (Real.log N)⁻¹ d =
      if p ∣ ∏ i, d i then 0 else realCoeff H (Real.log N)⁻¹ d := by
  have pos := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  unfold realCoeff dropPrime
  split
  · rename_i he
    obtain ⟨c,hc,m,e⟩ := he
    have t : c = d := by
      funext i
      have y := mul_left_cancel₀ (inv_ne_zero pos.ne') (e i)
      exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
        (show (c i:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast hc i)
        (show (d i:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast hd i) y)
    subst c
    rw [ite_eq_left m,mul_zero]
  · rename_i no
    rw [ite_eq_right (fun h => no ⟨d,hd,h,fun _ => rfl⟩)]

variable [DecidableEq ι]

theorem mask_coprime (hn : 1 < N) (hp : p.Prime) (f : S → Pick ι)
    (ne : pairedCoeff (dropPrime N p H) (Real.log N)⁻¹ f ≠ 0) :
    p.Coprime (jointMod (underlying S) f) := by
  have e (b : Bool) := mask_eval (H := H) hn p (side (underlying S) f b)
    (fun _ => allocated_pos (underlying_prime S) _ _)
  rw [pairedCoeff,e,e] at ne
  apply hp.coprime_iff_not_dvd.mpr
  intro m
  rcases hp.dvd_mul.mp (m.trans (joint_dvd f)) with u|u
  · exact ne (by rw [ite_eq_left u,zero_mul])
  · exact ne (by rw [ite_eq_left u,mul_zero])
end
end LargeGaps
