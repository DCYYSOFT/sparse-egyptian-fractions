import Explicit.PathError
namespace Explicit.Design
open LargeGaps Real Finset
open scoped Classical
noncomputable section
variable {N E n q : ℕ} {V : ℝ → ℝ}
structure ShortSupport (V : ℝ → ℝ) : Prop where
  bound : ∀ x, 0 ≤ x → |V x| ≤ 1
  zero : ∀ x, Explicit.Oscillation.reach < x → V x = 0

def longCoeff (N E : ℕ) (V : ℝ → ℝ) (d : ℕ) : ℂ :=
  if Squarefree d ∧ d.Coprime E then ((ArithmeticFunction.moebius d:ℝ)*V (coord N d):ℝ) else 0

theorem coeff_norm (b : ShortSupport V) (N E d : ℕ) : ‖longCoeff N E V d‖ ≤ 1 := by
  unfold longCoeff
  split
  · rename_i h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree h.1,Int.cast_one,one_mul]
    exact b.bound _ (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  simp

theorem coeff_restrict (q N E : ℕ) (V : ℝ → ℝ) :
    restrictQ q (longCoeff N E V) = longCoeff N (E*q) V := by
  funext d
  simp only [restrictQ,longCoeff,Nat.coprime_mul_iff_right]
  split_ifs <;> first | rfl | tauto

theorem coeff_sum (h : 1 < N) (b : ShortSupport V) (a : 0 < n) (E : ℕ) :
    divisorSum (longTop N) (longCoeff N E V) n =
      (sieveValue N (strip E n) V:ℂ) := by
  let S := (strip E n).divisors.filter Squarefree
  let I := Icc 1 (longTop N)
  let g := fun d => (ArithmeticFunction.moebius d:ℝ)*V (coord N d)
  have e : ∑ d ∈ S ∩ I, g d = ∑ d ∈ S, g d := by
    apply sum_subset (inter_subset_left)
    intro d m u
    have p := Nat.pos_of_mem_divisors (mem_filter.mp m).1
    have y : longTop N < d := lt_of_not_ge (fun z => u (mem_inter.mpr ⟨m,mem_Icc.mpr ⟨p,z⟩⟩))
    have z := (Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^Explicit.Oscillation.reach)).mp y
    have t : Explicit.Oscillation.reach < coord N d := by
      rw [coord,lt_div_iff₀ (log_pos (by exact_mod_cast h)),← log_rpow (by positivity : 0 < (N:ℝ))]
      exact log_lt_log (by positivity) z
    simp [g,b.zero _ t]
  rw [← square_sieve]
  change _ = Complex.ofReal (∑ d ∈ S, g d)
  rw [← e,inter_comm,← filter_mem_eq_inter,Complex.ofReal_sum,sum_filter]
  apply sum_congr rfl
  intro d _
  have m : d ∈ S ↔ d ∣ n ∧ Squarefree d ∧ d.Coprime E := by
    simp only [S,mem_filter,Nat.mem_divisors,(strip_positive E n).ne',ne_eq,not_false_eq_true,and_true]
    exact ⟨fun u => ⟨((strip_iff a.ne' u.2).mp u.1).1,u.2,((strip_iff a.ne' u.2).mp u.1).2⟩,
      fun u => ⟨(strip_iff a.ne' u.2.1).mpr ⟨u.1,u.2.2⟩,u.2.1⟩⟩
  simp only [longCoeff,m,g]
  split_ifs <;> first | rfl | tauto
end
end Explicit.Design
