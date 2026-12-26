import LargeGaps.Trim
namespace LargeGaps.Lines.Screen
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w c n N : ℕ} {L : Lines ι}
  (sc : L.Screen w c)
include sc

theorem trim_sieve (pre : n ≡ c [MOD modulus w]) (np : 0 < n) (hn : 1 < N)
    {H : (ι → ℝ) → ℝ} {s : ℝ} (hs : s ≤ 2) (h : narrow H s) :
    sieveSum (trim (cutoff w (N^2)) (L.eval n)) H (Real.log N)⁻¹ =
      sieveSum (L.eval n) H (Real.log N)⁻¹ := by
  have p (i : ι) : 0 < L.eval n i := Nat.add_pos_left (Nat.mul_pos (L.pos i) np) _
  have a := (sc.trim_isolated (cutoff w (N^2)) n).1
  apply sum_subset
  · intro d hd
    have m := (mem_squareTuples a).mp hd
    exact (mem_squareTuples p).mpr (fun i =>
      ⟨(m i).1.trans (Nat.gcd_dvd_left _ _),(m i).2⟩)
  intro d hd bad
  by_contra nz
  apply bad
  apply (mem_squareTuples a).mpr
  have m := (mem_squareTuples p).mp hd
  have v := (narrow_prod h hn d (fun i => Nat.pos_of_dvd_of_pos (m i).1 (p i)) nz).trans
    (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast hn.le) hs)
  rw [Real.rpow_two,← Nat.cast_pow] at v
  intro i
  refine ⟨Nat.dvd_gcd (m i).1 (sc.in_blanket pre i (m i).2 (m i).1 ?_),(m i).2⟩
  rw [← Nat.cast_prod] at v
  exact (Nat.le_of_dvd (prod_pos (fun j _ => Nat.pos_of_dvd_of_pos (m j).1 (p j)))
    (dvd_prod_of_mem d (mem_univ i))).trans (Nat.cast_le.mp v)

theorem trim_square (pre : n ≡ c [MOD modulus w]) (np : 0 < n) (hn : 1 < N)
    {H : (ι → ℝ) → ℝ} {s : ℝ} (hs : s ≤ 2) (h : narrow H s) :
    sieveSum (L.eval n) H (Real.log N)⁻¹ ^ 2 =
      ∑ f : cutoff w (N^2) → Pick ι, if hits (L.eval n) (cutoff w (N^2)) f then
        pairedCoeff H (Real.log N)⁻¹ f else 0 := by
  rw [← sc.trim_sieve pre np hn hs h,sieve_square (sc.trim_isolated _ n)]
  simp only [trim_hits,pairedCoeff]
end
end LargeGaps.Lines.Screen
