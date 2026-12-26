import LargeGaps.OmegaPower
import LargeGaps.PrimeUniform
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap
noncomputable section

def charCost (B : ℝ) (x : PrimitiveChar) := B^x.q.primeFactors.card / x.q

theorem shell_saving {q j : ℕ} (jp : 1 ≤ j) (h : shellTop j < q) :
    shellTop (j+1) ≤ q^2 := by
  rw [shell_power] at h ⊢
  apply le_trans _ (Nat.pow_le_pow_left h.le 2)
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shell_calc (j : ℕ) (A C Z : ℝ) :
    C*2^(j+1)/(shellTop j:ℝ)*(A*(Z*((2:ℝ)^(j+1))^30)) =
      (2^31*C*A)*Z*(1/2)^j := by
  rw [shell_power]
  push_cast
  simp only [pow_succ (2:ℝ) j,one_div,inv_pow]
  field_simp

theorem shell_estimate (ψ : 𝓢(ℝ,ℂ)) {B : ℝ} (hb : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {N j : ℕ} {I : Finset PrimitiveChar},
      WindowRange ψ N X → 1 ≤ j →
      (∀ x ∈ I, shellTop j < x.q ∧ x.q ≤ shellTop (j+1) ∧ x.q^200 ≤ X ∧ x.χ ≠ 1) →
      (∑ x ∈ I, charCost B x * ‖primeProbe ψ N X x‖) ≤
        K*(X*logSize X)*(1/2)^j := by
  obtain ⟨A,ap,t⟩ := prime_uniform ψ
  obtain ⟨C,cp,u⟩ := omega_power B hb
  refine ⟨2^31*C*A,by positivity,?_⟩
  filter_upwards [t] with X v N j I h jp bound
  have l := logSize_one X
  rcases I.eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,sum_empty]; positivity
  obtain ⟨lo,_,sz,_⟩ := bound y hy
  have r : shellTop (j+1)^100 ≤ X := (Nat.pow_le_pow_left (shell_saving jp lo) 100).trans
    (by rw [← pow_mul]; exact sz)
  have a := v (s := (2^(j+1))^2) (I := I) h (by positivity) r
    (fun x m => (bound x m).2.1) (fun x m => (bound x m).2.2.2)
  have z (x : PrimitiveChar) (m : x ∈ I) :
      charCost B x ≤ C*2^(j+1)/(shellTop j:ℝ) := by
    have e := bound x m
    exact div_le_div₀ (by positivity) (shell_bound cp u x.pos e.2.1)
      (by unfold shellTop; positivity) (by exact_mod_cast e.1.le)
  apply (sum_le_sum (fun x m => mul_le_mul_of_nonneg_right (z x m) (norm_nonneg _))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ C*2^(j+1)/(shellTop j:ℝ))).trans
  push_cast
  rw [← pow_mul ((2:ℝ)^(j+1)) 2 15]
  exact le_of_eq (shell_calc j A C (X*logSize X))
end
end LargeGaps
