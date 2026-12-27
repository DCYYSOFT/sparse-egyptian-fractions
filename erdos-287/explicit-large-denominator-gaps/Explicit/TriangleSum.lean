import Explicit.Triangle
namespace Explicit.Distribution
open Finset Real
noncomputable section
variable {X n : ℕ}

def rampWeight (X m : ℕ) : ℝ := 1-(m:ℝ)/X

theorem ramp_eval (h : 0 < X) (t : 0 < n) :
    ∑ i ∈ Ioc 0 (X/n), rampWeight X (n*i) = X/(2*(n:ℝ)) + residual X n := by
  have s (k : ℕ) : ∑ i ∈ Ioc 0 k, rampWeight X (n*i) =
      k - (n:ℝ)/X*(k*(k+1:ℝ)/2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _),ih,rampWeight]
      push_cast
      ring
  rw [s,residual,ripple,Nat.floor_div_natCast,Nat.floor_natCast]
  field_simp
  ring

theorem ramp_exchange (X : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ Ioc 0 X, rampWeight X b * ∑ d ∈ b.divisors, f d) =
    ∑ d ∈ Ioc 0 X, (∑ i ∈ Ioc 0 (X/d), rampWeight X (d*i))*f d := by
  simp only [mul_sum,sum_mul]
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun z _ => ⟨z.2,z.1/z.2⟩)
  · rintro ⟨b,d⟩ h
    obtain ⟨m,t⟩ := mem_sigma.mp h
    obtain ⟨u,v⟩ := mem_Ioc.mp m
    have a := Nat.pos_of_mem_divisors t
    have c := Nat.le_of_dvd u (Nat.dvd_of_mem_divisors t)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨a,c.trans v⟩,mem_Ioc.mpr ⟨Nat.div_pos c a,
      Nat.div_le_div_right v⟩⟩
  · rintro ⟨b,d⟩ h ⟨c,e⟩ t g
    have a := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)
    have v := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp t).2)
    simp at g a v
    obtain ⟨rfl,w⟩ := g
    rw [w,v] at a
    subst c
    rfl
  · rintro ⟨d,i⟩ h
    obtain ⟨a,t⟩ := mem_sigma.mp h
    have u := (mem_Ioc.mp a).1
    have v := mem_Ioc.mp t
    have z := Nat.mul_pos u v.1
    refine ⟨⟨d*i,d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨z,?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,z.ne'⟩⟩,?_⟩
    · rw [mul_comm];exact (Nat.le_div_iff_mul_le u).mp v.2
    · simp [Nat.mul_div_cancel_left _ u]
  · rintro ⟨b,d⟩ h
    dsimp only
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
end
end Explicit.Distribution
