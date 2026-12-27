import Explicit.BaseLong
namespace Explicit.Design
open Geometry Real Finset Mark Products Distribution
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b)

theorem pair_sub (U V : ℕ → ℝ) :
    D.pairAvg l m h (fun n => U n - V n) = D.pairAvg l m h U - D.pairAvg l m h V := by
  simp only [pairAvg,Weights.raw,mul_sub,sum_sub_distrib,sub_div]

theorem long_loss (c : Clear (scale M) p)
    (e : |D.pairAvg l m h (D.longSquare (scale M) a b)-yMain*yMain| ≤ 9/10^14)
    (u : ∀ i, i = a ∨ i = b → D.pairAvg l m h
      (fun n => D.tinyCount (scale M) i n * D.longSquare (scale M) a b n) ≤ 1/10^15) :
    |D.pairAvg l m h (fun n => (D.actual l m).Y a n * (D.actual l m).Y b n) -
      yMain*yMain| ≤ 0.0000000000001 := by
  let X := D.longSquare (scale M) a b
  let Y := fun n => (D.actual l m).Y a n * (D.actual l m).Y b n
  let Z := fun i n => D.tinyCount (scale M) i n * X n
  have r (n) : 0 ≤ X n := by unfold X longSquare;positivity
  have t (i n) : 0 ≤ Z i n := by unfold Z tinyCount;exact mul_nonneg (by positivity) (r n)
  have upper : D.pairAvg l m h Y ≤ D.pairAvg l m h X := by
    apply D.pair_mono
    intro n g
    unfold Y
    rw [D.base_long l m c a g,D.base_long l m c b g]
    split <;> split <;> first | rfl | simpa using r n
  have lower : D.pairAvg l m h (fun n => X n - Z a n - Z b n) ≤ D.pairAvg l m h Y := by
    apply D.pair_mono
    intro n g
    unfold Y
    rw [D.base_long l m c a g,D.base_long l m c b g]
    by_cases i : rough (scale M) (D.F n a)
    · rw [ite_eq_left i]
      by_cases j : rough (scale M) (D.F n b)
      · rw [ite_eq_left j]
        change X n - Z a n - Z b n ≤ X n
        linarith [t a n,t b n]
      rw [ite_eq_right j,mul_zero]
      have v : X n ≤ Z b n := le_mul_of_one_le_left (r n) (D.count_tiny b j)
      linarith [t a n]
    rw [ite_eq_right i,zero_mul]
    have v : X n ≤ Z a n := le_mul_of_one_le_left (r n) (D.count_tiny a i)
    linarith [t b n]
  rw [D.pair_sub l m h (fun n => X n-Z a n) (Z b),D.pair_sub l m h X (Z a)] at lower
  change |D.pairAvg l m h X-yMain*yMain| ≤ _ at e
  change |D.pairAvg l m h Y-yMain*yMain| ≤ _
  have i : D.pairAvg l m h (Z a) ≤ 1/10^15 := u a (Or.inl rfl)
  have j : D.pairAvg l m h (Z b) ≤ 1/10^15 := u b (Or.inr rfl)
  exact abs_le.mpr (by constructor <;> linarith only [i,j,lower,upper,(abs_le.mp e).1,(abs_le.mp e).2])
end
end Explicit.Design
