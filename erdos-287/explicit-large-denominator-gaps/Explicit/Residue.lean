import Explicit.Bonferroni
import Mathlib.Data.Int.CardIntervalMod
namespace Explicit.Sieve
open Finset
noncomputable section

def hit (d v n : ℕ) : ℝ := if n ≡ v [MOD d] then 1 else 0
def events (R : ℕ → Finset ℕ) (n i : ℕ) := ∑ a ∈ R i, hit i a n
def density (R : ℕ → Finset ℕ) (i : ℕ) := ((R i).card:ℝ)/i

theorem hit_count {d l u : ℕ} (hd : 0 < d) (h : l ≤ u) (v : ℕ) :
    |(∑ n ∈ Ioc l u, hit d v n) - ((u:ℝ)-l)/d| ≤ 1 := by
  let f := fun n : ℕ => ((n:ℚ)-v)/d
  have e : f l ≤ f u := by unfold f; gcongr
  have z := Nat.Ioc_filter_modEq_card l u hd v
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono e))] at z
  have a : (((Ioc l u).filter (fun n => n ≡ v [MOD d])).card:ℝ) =
      (⌊f u⌋:ℝ) - (⌊f l⌋:ℝ) := by exact_mod_cast z
  have b : |((⌊f u⌋:ℚ)-(⌊f l⌋:ℚ)) - ((u:ℚ)-l)/d| ≤ 1 := by
    rw [show ((u:ℚ)-l)/d = f u - f l by unfold f; ring,abs_le]
    constructor <;> linarith [Int.floor_le (f u),Int.lt_floor_add_one (f u),
      Int.floor_le (f l),Int.lt_floor_add_one (f l)]
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,a]
  have hc := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at hc
  exact hc

theorem hit_crt {d p : ℕ} (g : d.Coprime p) (v a n : ℕ) :
    hit d v n * hit p a n = hit (d*p) (Nat.chineseRemainder g v a) n := by
  have t : n ≡ (Nat.chineseRemainder g v a).val [MOD d*p] ↔
      n ≡ v [MOD d] ∧ n ≡ a [MOD p] := by
    constructor
    · intro m
      exact ⟨(m.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder g v a).property.1,
        (m.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder g v a).property.2⟩
    · exact fun h => Nat.chineseRemainder_modEq_unique g h.1 h.2
  simp only [hit,t]
  split_ifs <;> simp_all
end
end Explicit.Sieve
