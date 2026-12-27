import Explicit.MixedSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace Explicit.Lattice.Rays
open Real Finset
noncomputable section
def codeNum (d s : ℤ) :=
  2*(3465*d*s^10+1155*d^3*s^8+693*d^5*s^6+495*d^7*s^4+385*d^9*s^2+315*d^11)
def codeDen (s : ℤ) := 3465*s^11
def validLog (a b L : ℤ) : Prop :=
  0 < a ∧ a ≤ b ∧ 40*(b-a) ≤ b+a ∧
    |10^18*codeNum (b-a) (b+a)-L*codeDen (b+a)| ≤ codeDen (b+a)
instance (a b L : ℤ) : Decidable (validLog a b L) := by unfold validLog;infer_instance

theorem code_cast {d s : ℤ} (h : 0 < s) :
    (codeNum d s:ℝ)/codeDen s =
      2*∑ i ∈ range 6, ((d:ℝ)/s)^(2*i+1)/(2*(i:ℝ)+1) := by
  have y : (0:ℝ) < s := by exact_mod_cast h
  unfold codeNum codeDen
  norm_num [sum_range_succ]
  field_simp
  ring

theorem log_tail {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1/40) :
    |log ((1+x)/(1-x))-2*∑ i ∈ range 6, x^(2*i+1)/(2*(i:ℝ)+1)| ≤ 1/10^20 := by
  have t : |x| < 1 := by rw [abs_of_nonneg p];linarith
  have e := sum_range_sub_log_div_le t 6
  rw [abs_of_nonneg p] at e
  have u : x^(2*6+1)/(1-x^2) ≤ 1/(2*10^20) := by
    have k := pow_le_pow_left₀ p q 2
    rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
    linarith only [k,pow_le_pow_left₀ p q (2*6+1)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (e.trans u)]

theorem validLog.bound {a b L : ℤ} (v : validLog a b L) :
    |log ((b:ℝ)/a)-L/10^18| ≤ 2/10^18 := by
  obtain ⟨p,q,h,t⟩ := v
  have u : 0 < b+a := by omega
  have w : 0 < codeDen (b+a) := by unfold codeDen;positivity
  have z : (0:ℝ) < codeDen (b+a) := by exact_mod_cast w
  have e : |(codeNum (b-a) (b+a):ℝ)/codeDen (b+a)-L/10^18| ≤ 1/10^18 := by
    have y : |10^18*(codeNum (b-a) (b+a):ℝ)-L*codeDen (b+a)| ≤ (codeDen (b+a):ℝ) := by
      exact_mod_cast t
    rw [div_sub_div _ _ z.ne' (by norm_num : (10:ℝ)^18 ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ) < codeDen (b+a)*10^18),
      div_le_iff₀ (by positivity),mul_comm (codeNum _ _:ℝ),mul_comm (codeDen _:ℝ) (L:ℝ)]
    exact y.trans_eq (by ring)
  have s : (0:ℝ) < a := by exact_mod_cast p
  have r : (0:ℝ) < (↑(b+a:ℤ):ℝ) := by exact_mod_cast u
  let x := ((b-a:ℤ):ℝ)/(↑(b+a:ℤ):ℝ)
  have g : 0 ≤ x := div_nonneg (by exact_mod_cast sub_nonneg.mpr q) r.le
  have k : x ≤ 1/40 := by
    unfold x;rw [div_le_iff₀ r]
    linarith only [show 40*((b-a:ℤ):ℝ) ≤ (↑(b+a:ℤ):ℝ) by exact_mod_cast h]
  have f : (1+x)/(1-x) = (b:ℝ)/a := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) s.ne']
    unfold x
    field_simp
    push_cast
    ring
  have l := log_tail g k
  rw [f] at l
  rw [code_cast u] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add l e).trans (by norm_num))
end
end Explicit.Lattice.Rays
