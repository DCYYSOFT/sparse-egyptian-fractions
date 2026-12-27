import Explicit.Exceptional
namespace Explicit.Distribution
open Real LargeGaps
noncomputable section
variable {H M : ℕ}

def shift (N : ℕ) := 1/(10^8*Y N)
theorem shift_box (h : 10000 ≤ H) (m : onset H ≤ M) :
    1000 ≤ Y (scale M) ∧ Z (scale M) ≤ Y (scale M) ∧
    Box (Y (scale M)) (shift (scale M)) := by
  have g : (10:ℝ) ≤ log (scale M) := Design.log_ten h m
  have u : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (1000:ℝ)^3 ≤ log (scale M) := by
    refine le_trans ?_ (frequency_room h m)
    exact (show (1000:ℝ)^3 ≤ (10000:ℝ)^16 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) u _)
  have b := rpow_le_rpow (by norm_num) a (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ)≤1000)] at b
  norm_num at b
  have t : 1000 ≤ Y (scale M) := b
  have v : 0 < Y (scale M) := by linarith
  exact ⟨t,rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1:ℝ)/5 ≤ 1/3),
    ⟨t,by unfold shift;positivity,by unfold shift;field_simp⟩⟩

def Clear (N p : ℕ) : Prop :=
  (log p ≤ 4*Z N) ∧
  (∀ x : PrimitiveChar, p.Coprime x.q → ¬ exception (Y N) (shift N) (Z N) x) ∧
  ∀ β t : ℝ, Candidate (Y N) (shift N) β t → regularZeta (atHeight β t) ≠ 0

theorem uniform_prime (h : 10000 ≤ H) (m : onset H ≤ M) :
    ∃ p : ℕ, (p ≠ 1 → p.Prime ∧ H^2 < p) ∧ Clear (scale M) p := by
  obtain ⟨_,r,U⟩ := shift_box h m
  obtain ⟨p,a,b,c⟩ := choose_exception h m _ (U.unique_exception r)
    (fun x u => by
      obtain ⟨i,j,k⟩ := U.exclusion_size r x u
      refine ⟨i,j,k.trans_eq ?_⟩
      unfold shift boxWidth
      ring)
  exact ⟨p,a,b,c,fun _ _ g => U.zeta_free g⟩

theorem cleared {p : ℕ} (d : Clear (scale M) p)
    (x : PrimitiveChar) [NeZero x.q] (c : p.Coprime x.q) (u : x.χ ≠ 1)
    (v : (x.q:ℝ) ≤ exp (4*Z (scale M))) {s : ℂ}
    (b : 1-boxWidth (scale M) ≤ s.re) (t : |s.im| ≤ 2*exp (4*Y (scale M))) :
    x.χ.LFunction s ≠ 0 := by
  rcases le_total 1 s.re with g|g
  · exact x.χ.LFunction_ne_zero_of_one_le_re (.inl u) g
  intro z
  have e : shift (scale M)/100 = boxWidth (scale M) := by unfold shift boxWidth; ring
  apply d.2.1 x c
  refine ⟨u,v,s.re,s.im,⟨by rwa [e],g,t⟩,?_⟩
  rwa [show atHeight s.re s.im = s by apply Complex.ext <;> simp]
end
end Explicit.Distribution
