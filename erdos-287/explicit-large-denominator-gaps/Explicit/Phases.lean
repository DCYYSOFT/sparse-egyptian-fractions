import Explicit.Table
import Explicit.Frequency
namespace Explicit
open Finset AddChar ZMod
noncomputable section
theorem powers_error (n : ℕ) (m : n < 26) :
    ‖stdAddChar (n:Freq) - approxRoot n‖ ≤ (n:ℝ)*0.000003 := by
  induction n with
  | zero => simp [table_one]
  | succ n ih =>
    obtain ⟨a,b⟩ := table_step n (by omega)
    have u : ‖stdAddChar (1:Freq)‖ = 1 := by
      rw [stdAddChar_apply]; exact Circle.norm_coe _
    rw [Nat.cast_succ, map_add_eq_mul, Nat.cast_succ]
    rw [show stdAddChar (n:Freq)*stdAddChar (1:Freq) - approxRoot (n+1) =
      (stdAddChar (n:Freq) - approxRoot n)*stdAddChar (1:Freq) +
      approxRoot n*(stdAddChar (1:Freq) - rootApprox) +
      (approxRoot n*rootApprox - approxRoot (n+1)) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) b).trans ?_)
    rw [norm_mul,norm_mul,u,mul_one]
    linarith [ih (by omega),mul_le_mul a root_error (norm_nonneg _) (by norm_num)]

def ix (x : Vertex) (j : Freq) := (finEquiv 26 x * j).val
def rsum (f : ℕ → ℤ) (j : Freq) := ∑ x ∈ startSet, f (ix x j)
theorem approx_error (j : Freq) :
    ‖(∑ x ∈ startSet, phase x j) - ∑ x ∈ startSet, approxRoot (ix x j)‖ ≤ 7*0.000075 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have t (x : Vertex) (_ : x ∈ startSet) :
      ‖phase x j - approxRoot (ix x j)‖ ≤ 0.000075 := by
    have b : ix x j < 26 := val_lt _
    have a := powers_error (ix x j) b
    unfold ix at *
    rw [natCast_zmod_val] at a
    exact a.trans (by have h : ((finEquiv 26 x * j).val:ℝ) ≤ 25 := by exact_mod_cast Nat.le_of_lt_succ b
                      linarith)
  simpa [start_size] using sum_le_sum t
end
end Explicit
