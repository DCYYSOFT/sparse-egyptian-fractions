import Explicit.ZetaPole
import LargeGaps.ExtractZeta
namespace Explicit
open Filter Finset Real
noncomputable section
def eulerTerm (t : ℝ) (q : Nat.Primes) := 1/(q.val:ℝ)^(1+t)

theorem euler_pos {t : ℝ} (h : 0 < t) (q : Nat.Primes) :
    0 ≤ eulerTerm t q ∧ eulerTerm t q < 1 := by
  have p : (1:ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have g := Real.one_lt_rpow p (show 0 < 1+t by positivity)
  exact ⟨by unfold eulerTerm; positivity,(div_lt_one (by linarith : 0 < (q.val:ℝ)^(1+t))).mpr g⟩

theorem real_euler {t : ℝ} (h : 0 < t) :
    HasProd (fun q : Nat.Primes => (1-eulerTerm t q)⁻¹) ‖riemannZeta ((1+t:ℝ):ℂ)‖ := by
  have a : 1 < ((1+t:ℝ):ℂ).re := by rw [Complex.ofReal_re];linarith
  apply (riemannZeta_eulerProduct_hasProd a).norm.congr_fun
  intro q
  have e : (q.val:ℂ)^(-((1+t:ℝ):ℂ)) = (eulerTerm t q:ℂ) := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg _),
      Real.rpow_neg (Nat.cast_nonneg _),eulerTerm,one_div]
  rw [e,norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (euler_pos h q).2.le)]

theorem real_euler_partial {t : ℝ} (h : 0 < t) (S : Finset Nat.Primes) :
    ∏ q ∈ S, (1+eulerTerm t q) ≤ ‖riemannZeta ((1+t:ℝ):ℂ)‖ := by
  apply ge_of_tendsto (real_euler h)
  filter_upwards [eventually_ge_atTop S] with T m
  refine (prod_le_prod_of_subset_of_one_le₀ m (f := fun q => 1+eulerTerm t q)
    (fun q _ => add_nonneg zero_le_one (euler_pos h q).1) (fun q _ _ => le_add_of_nonneg_right (euler_pos h q).1)).trans ?_
  apply prod_le_prod₀ (fun q _ => add_nonneg zero_le_one (euler_pos h q).1)
  intro q _
  rw [← one_div,le_div_iff₀ (sub_pos.mpr (euler_pos h q).2)]
  nlinarith [sq_nonneg (eulerTerm t q)]
end
end Explicit
