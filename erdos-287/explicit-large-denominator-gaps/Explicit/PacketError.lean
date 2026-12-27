import Explicit.Induced
namespace Explicit.Products
open Real Distribution LargeGaps Finset
open scoped Classical
noncomputable section
variable {N p q r n F d : ℕ}

def defect (N p r Q n : ℕ) :=
  (if n ≡ r [MOD Q] then (1:ℂ) else 0) - packet N p r Q n / (Q.totient:ℂ)

theorem no_defect (v : q ≤ maxLevel N) (c : p.Coprime q)
    (a : r.Coprime q) (b : n.Coprime q) (t : 0 < q) : defect N p r q n = 0 := by
  let _ : NeZero q := ⟨t.ne'⟩
  rw [defect,packet,← full_orth v c a b]
  split
  · rw [div_self (by exact_mod_cast (Nat.totient_pos.mpr t).ne'),sub_self]
  · simp

theorem reduce_defect (v : F*q ≤ maxLevel N) (c : p.Coprime (F*q))
    (a : r.Coprime (F*q)) (b : n.Coprime F) (s : Squarefree q) (e : n.gcd q = d)
    (t : 0 < F*q) (z : d ≠ 1) (k : F.Coprime q) :
    ‖defect N p r (F*q) n‖ =
      if n ≡ r [MOD F*(q/d)] then (d.totient:ℝ)⁻¹ else 0 := by
  have i : d ∣ q := e ▸ Nat.gcd_dvd_right n q
  have w : ¬n ≡ r [MOD F*q] := by
    intro g
    have y := (show n.Coprime (F*q) from g.gcd_eq.trans a.gcd_eq_one).of_dvd_right (dvd_mul_left q F)
    exact z (e.symm.trans y.gcd_eq_one)
  have g : d*(F*(q/d)) = F*q := by rw [mul_left_comm,Nat.mul_div_cancel' i]
  have h : d.Coprime (F*(q/d)) := (k.symm.of_dvd_left i).mul_right
    (Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' i]))
  have u : 0 < F*(q/d) := (Nat.pos_of_mul_pos_left (g.symm ▸ t))
  have f : (F*q).totient = d.totient * (F*(q/d)).totient := by
    rw [← g,Nat.totient_mul h]
  rw [defect,ite_eq_right w,zero_sub,norm_neg,packet_reduce v c a b s e t,f,Nat.cast_mul]
  split
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    have := Nat.totient_pos.mpr u
    rw [mul_comm (d.totient:ℝ),div_mul_eq_div_div,div_self (by positivity),one_div]
  · simp
end
end Explicit.Products
