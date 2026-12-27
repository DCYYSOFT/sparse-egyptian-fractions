import Explicit.OffDiagonal
namespace Explicit
open Finset
noncomputable section
theorem base_norm : ∑ i, |lifted baseInt i| = 1 := by
  have e : l1Int baseInt = 10000000 := by decide +kernel
  rw [l1_lifted,e]
  norm_num
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}

theorem off_rest {X Y : Entry → Ω → ℝ}
    (sq : |off P k (combine (lifted baseInt) X) (combine (lifted baseInt) Y)| ≤ 0.0000000001)
    (hy : ∀ a b, control b → |off P k (X a) (Y b)| ≤ 0.0000000001)
    (hx : ∀ a b, control a → |off P k (X a) (Y b)| ≤ 0.0000000001) (j : Freq) :
    |off P k (combine (residualWeights j) X) (combine (residualWeights j) Y)| ≤ 0.00000001 := by
  let A := lifted baseInt
  let C := controlWeights j
  let R := residualWeights j
  have b : |off P k (combine C X) (combine A Y)| ≤ 0.00000000033 := by
    refine (off_linear P (e := 0.00000000033) ?_).trans ?_
    · intro i _
      rw [off_symm]
      exact off_ctrl P (fun a m => by rw [off_symm];exact hx a i m) j
    · unfold A;rw [base_norm,one_mul]
  have r : |off P k (combine R X) (combine C Y)| ≤ 0.000000001419 := by
    rw [off_symm]
    refine (off_linear P (e := 0.00000000033) ?_).trans ?_
    · intro i _
      rw [off_symm]
      exact off_ctrl P (hy i) j
    · unfold R residualWeights;linarith [norm_rest (isDC j)]
  have e (U : Entry → Ω → ℝ) : combine R U = fun n => combine A U n - combine C U n :=
    funext (combine_residual j U)
  change |off P k (combine R X) (combine R Y)| ≤ _
  rw [e Y,off_sub,off_symm P (combine R X) (combine A Y),e X,off_sub,
    off_symm P (combine A Y) (combine A X),off_symm P (combine A Y) (combine C X)]
  rw [e X] at r
  change |off P k (combine A X) (combine A Y)| ≤ _ at sq
  rw [abs_le] at sq r b ⊢
  constructor <;> linarith
end
end Explicit
