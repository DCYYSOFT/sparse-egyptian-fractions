import Explicit.PacketError
set_option maxRecDepth 8192
namespace Explicit.Products
open Real Distribution LargeGaps Finset
noncomputable section
variable {H M N F n d : ℕ}

theorem product_rough (ws : List Window) (v : ∀ w ∈ ws, valid N w)
    (t : 0 < log N) (e : coeff ws n ≠ 0) : rough N n := by
  classical
  induction ws generalizing n with
  | nil =>
    simp [coeff,ArithmeticFunction.one_apply] at e
    subst n
    simp [rough]
  | cons w ws ih =>
    rw [coeff_cons] at e
    obtain ⟨p,i,y⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp (mem_filter.mp i).1
    have g := v w (by simp)
    have m := Nat.mul_div_cancel' b
    have k := mul_ne_zero_iff.mp (m.symm ▸ c : p*(n/p) ≠ 0)
    have j : n.primeFactors = {p} ∪ (n/p).primeFactors :=
      (congrArg Nat.primeFactors m.symm).trans (by rw [Nat.primeFactors_mul k.1 k.2,a.primeFactors])
    intro q u
    rw [j,mem_union,mem_singleton] at u
    rcases u with rfl|u
    · rw [coord,lt_div_iff₀ t,one_div,inv_mul_eq_div]
      exact g.2.1.trans_lt (log_lt_log g.1 (mem_filter.mp i).2.2.1)
    · exact ih (fun z t => v z (by simp [t])) y q u

theorem rough_dvd (t : 0 < log N) (g : rough N n) (e : 0 < n)
    (v : d ∣ n) (w : d ≠ 1) : exp (log N/10^70) < d := by
  obtain ⟨r,p,a⟩ := Nat.exists_prime_and_dvd w
  have b := g r (p.mem_primeFactors (a.trans v) e.ne')
  rw [coord,lt_div_iff₀ t,one_div,inv_mul_eq_div] at b
  exact ((lt_log_iff_exp_lt (Nat.cast_pos.mpr p.pos)).mp b).trans_le
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos v e) a))

theorem rough_base (h : 10000 ≤ H) (m : onset H ≤ M) (g : rough (scale M) n)
    (e : 0 < n) (v : (F:ℝ) ≤ exp (log (scale M)/10^70)) (p : 0 < F) :
    n.Coprime F := by
  by_contra y
  have t := rough_dvd (by linarith [Design.log_ten h m] : 0 < log (scale M)) g e
    (Nat.gcd_dvd_left n F) (show n.gcd F ≠ 1 from y)
  exact t.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd p (Nat.gcd_dvd_right _ _))).trans v)
end
end Explicit.Products
