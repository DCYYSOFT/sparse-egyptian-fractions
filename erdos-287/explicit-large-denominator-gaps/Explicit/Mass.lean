import Explicit.Support
namespace Explicit.Sieve
open Finset Real
noncomputable section
def mass (T : Finset ℕ) := ∑ p ∈ T, 1/(p:ℝ)

theorem mass_union (T U : Finset ℕ) : mass (T ∪ U) ≤ mass T + mass U := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem mass_count {T : Finset ℕ} {k : ℕ} (p : 0 < k) (h : ∀ q ∈ T, k < q) :
    mass T ≤ (T.card:ℝ)/k := by
  have t := sum_le_card_nsmul T (fun q => 1/(q:ℝ)) (1/(k:ℝ))
    (fun q m => one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (h q m).le))
  simpa [mass,div_eq_mul_inv] using t

theorem support_mass {T : Finset ℕ} {H : ℕ} (p : ℕ) (h : 1000 ≤ H)
    (l : 1000 ≤ log H) (c : T.card ≤ H) (b : ∀ n ∈ T, n ≤ 2*H^(54*H)) :
    mass (support H p T) ≤ 2 := by
  have hp : 0 < H := by omega
  have hr : (1000:ℝ) ≤ H := by exact_mod_cast h
  have a : mass (differences T H) ≤ 0.014 := by
    refine (mass_count (k := H^4) (by positivity) ?_).trans ?_
    · intro q m
      obtain ⟨x,_,r⟩ := mem_biUnion.mp m
      exact (mem_filter.mp r).2
    rw [div_le_iff₀ (by positivity)]
    have t : ((differences T H).card:ℝ) ≤ 14*(H:ℝ)^3 := by
      exact_mod_cast differences_bound (by omega) c b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (H:ℝ)^3 by positivity)]
  have e : mass (extra H p) ≤ 0.001 := by
    refine (mass_count (k := H^2) (by positivity) (fun q m => (mem_filter.mp m).2)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have t : ((extra H p).card:ℝ) ≤ 1 := by exact_mod_cast extra_card
    rw [Nat.cast_pow]
    exact t.trans (by nlinarith [sq_nonneg ((H:ℝ)-500)])
  have u : mass (ordinary H) ≤ 1.93 := small_harmonic (by omega) l
  unfold support
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans ?_
  exact (mass_union _ _).trans ((add_le_add ((mass_union _ _).trans (add_le_add u a)) e).trans
    (by norm_num))
end
end Explicit.Sieve
