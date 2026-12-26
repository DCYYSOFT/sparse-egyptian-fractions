import LargeGaps.Response
namespace LargeGaps
open Finset Lines
noncomputable section

theorem modulus_two : modulus 2 = 2 := by
  have e : below 2 = {⟨2,Nat.prime_two⟩} := by
    ext p
    erw [mem_singleton,Subtype.ext_iff]
  erw [modulus,e,prod_singleton]

def straight : Lines Unit where
  A _ := 1
  B _ := 0
  pos _ := by decide
  primitive _ := Nat.coprime_one_left _
  distinct i j h := (h (Subsingleton.elim _ _)).elim
  admissible p hp := ⟨1,hp.one_lt,fun _ => by simpa using hp.not_dvd_one⟩

theorem straight_eval (n : ℕ) (i : Unit) : straight.eval n i = n := by simp [eval,straight]

theorem odd_screen : straight.Screen 2 1 := by
  refine ⟨?_,fun _ => by simp [straight],fun _ _ => by simp [straight]⟩
  intro n hn i p hp pu
  rw [modulus_two] at hn
  rw [straight_eval,show p = 2 from le_antisymm pu hp.two_le]
  exact fun d => Nat.prime_two.not_dvd_one
    (Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr d)))

def softLine (_ _ : Unit) := auxLine (by norm_num : (1:ℝ)/16 < 1/8)
def soft := tensorSum univ softLine

theorem soft_at (x : Unit → ℝ) : soft x = (softLine () ()).f (x ()) := by
  simp [soft,tensorSum]

theorem soft_narrow : narrow soft (1/8) := by
  intro r _ nz
  rw [soft_at] at nz
  simp only [Fintype.sum_unique]
  exact le_of_not_gt fun h => nz (aux_cut (by norm_num : (0:ℝ)<1/16) _ h.le)

def oddWeight (N n : ℕ) := straight.selected 2 1 soft N n

theorem odd_nonneg (N n : ℕ) : 0 ≤ oddWeight N n := by
  unfold oddWeight selected
  split <;> positivity

theorem odd_prime {N p : ℕ} (hn : 2 ≤ N) (hp : p.Prime) (big : N < p) :
    oddWeight N p = 1 := by
  have o : p ≡ 1 [MOD modulus 2] := by
    rw [modulus_two]
    exact Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
  rw [oddWeight,selected,ite_eq_left o,sieveSum]
  let one := fun _ : Unit => (1:ℕ)
  have pos (i : Unit) : 0 < straight.eval p i := by rw [straight_eval]; exact hp.pos
  rw [sum_eq_single_of_mem one ((mem_squareTuples pos).mpr (fun _ => ⟨one_dvd _,squarefree_one⟩))]
  · simp only [realCoeff,soft_at,one,Fintype.prod_unique,Nat.cast_one,Real.log_one,mul_zero,
      softLine,aux_at_zero (by norm_num : (0:ℝ)<1/16)]
    simp
  · intro d hd ne
    have eq := ((mem_squareTuples pos).mp hd ()).1
    rw [straight_eval] at eq
    have dp := (hp.eq_one_or_self_of_dvd _ eq).resolve_left
      (fun e => ne (funext fun i => by cases i; exact e))
    unfold realCoeff
    rw [soft_at,dp]
    apply mul_eq_zero_of_right
    apply aux_cut (by norm_num : (0:ℝ)<1/16)
    have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    have g := Real.log_le_log (show (0:ℝ)<N by positivity) (Nat.cast_le.mpr big.le)
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ l).mpr (by linarith)
end
end LargeGaps
