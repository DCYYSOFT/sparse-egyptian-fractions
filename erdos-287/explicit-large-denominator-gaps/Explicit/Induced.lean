import Explicit.E1Product
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {N p q r n F d : ℕ}

def packet (N p r q n : ℕ) :=
  ∑ x ∈ full N p, if x.q ∣ q then conj (x.val r)*x.val n else 0

theorem packet_drop (w : d ∣ n) :
    packet N p r (d*q) n = packet N p r q n := by
  refine sum_congr rfl fun x _ => ?_
  by_cases t : n.Coprime x.q
  · have a := Nat.Coprime.of_dvd_left w t
    simp only [show x.q ∣ d*q ↔ x.q ∣ q from
      ⟨a.symm.dvd_of_dvd_mul_left,fun i => dvd_mul_of_dvd_right i _⟩]
  · have e : x.val n = 0 := MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp t)
    simp [e]

theorem reduced_unit (s : Squarefree q) (e : n.gcd q = d) :
    n.Coprime (q/d) := by
  subst d
  have a := Nat.gcd_dvd_right n q
  have b : (n.gcd q).Coprime (q/n.gcd q) := Nat.coprime_of_squarefree_mul
    (by rwa [Nat.mul_div_cancel' a])
  have t := (show n.gcd (q/n.gcd q) ∣ (n.gcd q).gcd (q/n.gcd q) from
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
        (Nat.div_dvd_of_dvd a))) (Nat.gcd_dvd_right _ _))
  rw [b.gcd_eq_one] at t
  exact Nat.dvd_one.mp t

theorem packet_reduce (v : F*q ≤ maxLevel N) (c : p.Coprime (F*q))
    (a : r.Coprime (F*q)) (b : n.Coprime F) (s : Squarefree q) (e : n.gcd q = d)
    (t : 0 < F*q) :
    packet N p r (F*q) n =
      if n ≡ r [MOD F*(q/d)] then ((F*(q/d)).totient:ℂ) else 0 := by
  have i : d ∣ q := e ▸ Nat.gcd_dvd_right n q
  have j : d ∣ n := e ▸ Nat.gcd_dvd_left n q
  have g : d*(F*(q/d)) = F*q := by rw [mul_left_comm,Nat.mul_div_cancel' i]
  have w : F*(q/d) ∣ F*q := ⟨d,by rw [mul_comm _ d];exact g.symm⟩
  let _ : NeZero (F*(q/d)) := ⟨by intro h;rw [h,mul_zero] at g;omega⟩
  conv_lhs => arg 4;rw [← g]
  rw [packet_drop j]
  exact (full_orth ((Nat.le_of_dvd t w).trans v) (c.of_dvd_right w) (a.of_dvd_right w)
    (b.mul_right (reduced_unit s e))).symm
end
end Explicit.Products
