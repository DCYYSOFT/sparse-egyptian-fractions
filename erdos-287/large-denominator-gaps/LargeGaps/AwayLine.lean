import LargeGaps.MaskedBound
import LargeGaps.PrimeDifference
namespace LargeGaps
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {N p n : ℕ}

def awayLine (N p : ℕ) (v : ℝ → ℝ) (x : ℝ) :=
  if ∃ d : ℕ, 0 < d ∧ p ∣ d ∧ Real.log d / Real.log N = x then 0 else v x

theorem log_injective_nat (hn : 1 < N) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (eq : Real.log d / Real.log N = Real.log e / Real.log N) : d = e := by
  have pos := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
    (show (d:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast hd)
    (show (e:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast he)
    ((div_left_inj₀ pos.ne').mp eq))

theorem away_eval (hn : 1 < N) (p : ℕ) (v : ℝ → ℝ) {d : ℕ} (hd : 0 < d) :
    awayLine N p v (Real.log d/Real.log N) =
      if p ∣ d then 0 else v (Real.log d/Real.log N) := by
  unfold awayLine
  split
  · rename_i he
    obtain ⟨e,h,m,t⟩ := he
    exact (ite_eq_left (log_injective_nat hn h hd t ▸ m : p ∣ d)).symm
  · rename_i he
    exact (ite_eq_right (fun m => he ⟨d,hd,m,rfl⟩)).symm

theorem away_sieve (hn : 1 < N) (hp : p.Prime) (m : p ∣ n) (v : ℝ → ℝ) :
    sieveValue N n (awayLine N p (difference (Real.log p / Real.log N) v)) =
      sieveValue N n v := by
  rw [sieve_difference hp m N v,awayDivisors,sum_filter,← square_sieve]
  apply sum_congr rfl
  intro d hd
  rw [away_eval hn _ _ (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)]
  by_cases e : p ∣ d <;> simp [e]

theorem drop_eval (hn : 1 < N) (p : ℕ) (H : (ι → ℝ) → ℝ) (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    dropPrime N p H (fun i => Real.log (d i) / Real.log N) =
      if p ∣ ∏ i, d i then 0 else H (fun i => Real.log (d i) / Real.log N) := by
  simp only [dropPrime,inv_mul_eq_div]
  split
  · rename_i he
    obtain ⟨e,he,m,t⟩ := he
    have u : e = d := funext (fun i => log_injective_nat hn (he i) (hd i) (t i))
    subst e
    rw [ite_eq_left m]
  · rename_i he
    rw [ite_eq_right (fun m => he ⟨d,hd,m,fun _ => rfl⟩)]
end
end LargeGaps
