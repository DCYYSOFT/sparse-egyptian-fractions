import Explicit.Potential
namespace Explicit.Local
open Real
noncomputable section
def loss (H : ℕ) (x : ℝ) := H*log (1-x) - log (1-H*x)

theorem log_tail {x : ℝ} (_u : 0 ≤ x) (v : x ≤ 1/2) :
    -x-2*x^2 ≤ log (1-x) := by
  have h : 0 < 1-x := by linarith
  have g := Sieve.lower_log_difference (by norm_num : (0:ℝ)<1) h
  rw [log_one,sub_zero] at g
  apply le_trans _ g
  rw [le_div_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg x)]

theorem loss_bound {H : ℕ} {x : ℝ} (u : 0 ≤ x) (v : x ≤ 1/2)
    (m : H*x ≤ 1/2) : 0 ≤ loss H x ∧ loss H x ≤ 2*(H*x)^2 := by
  have p : 0 < 1-x := by linarith
  have r : 0 < 1-H*x := by linarith
  have a : 1-H*x ≤ (1-x)^H := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -x by linarith) H
  have b := log_le_log r a
  rw [log_pow] at b
  have c := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) (Nat.cast_nonneg H)
  unfold loss
  exact ⟨sub_nonneg.mpr b,by linarith [log_tail (by positivity) m]⟩

def term (H E n : ℕ) :=
  if n.Prime ∧ ¬n ∣ E then loss H (1/n) else 0

theorem term_bound {H E : ℕ} (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E)
    (n : ℕ) : 0 ≤ term H E n ∧ term H E n ≤ 2*(H:ℝ)^2*(1/n)^2 := by
  unfold term
  split
  next t =>
    have g : H^2 < n := lt_of_not_ge fun u => t.2 (e n t.1 u)
    have a : 2*H ≤ n := by nlinarith
    have b : 2*(H:ℝ) ≤ n := by exact_mod_cast a
    have p : (2:ℝ) ≤ H := by exact_mod_cast h
    have r : (0:ℝ) < n := by linarith
    have c := loss_bound (by positivity : 0 ≤ 1/(n:ℝ))
      ((div_le_iff₀ r).mpr (by linarith))
      (show H * (1/(n:ℝ)) ≤ 1/2 by rw [← mul_div_assoc,div_le_iff₀ r];linarith)
    rw [mul_pow,← mul_assoc] at c
    exact c
  next => exact ⟨le_rfl,by positivity⟩
end
end Explicit.Local
