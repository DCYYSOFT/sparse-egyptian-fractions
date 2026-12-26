import LargeGaps.Sample
namespace LargeGaps.Lines
open Filter Finset
variable {ι : Type*} [Fintype ι] (L : Lines ι) {a b : ℝ}

theorem value_size (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ window a b N, ∀ i, 0 < L.eval n i ∧ L.eval n i ≤ N^2 := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i, (L.A i:ℝ)*b+L.B i ≤ N :=
    eventually_all.mpr (fun i => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop _))
  filter_upwards [h,eventually_ge_atTop 1] with N H hp n hn i
  obtain ⟨p,u⟩ := (mem_window ha.le hb.le).mp hn
  have np : 0 < n := by exact_mod_cast lt_trans (by positivity : 0 < a*(N:ℝ)) p
  refine ⟨Nat.add_pos_left (Nat.mul_pos (L.pos i) np) _,?_⟩
  have e : (L.A i:ℝ)*n+L.B i ≤ (N:ℝ)^2 := by
    have v : (1:ℝ) ≤ N := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (L.A i)),
      mul_le_mul_of_nonneg_right (H i) (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (L.B i))]
  unfold eval
  exact_mod_cast e

theorem Screen.isolated_eventually {w c : ℕ} {L : Lines ι} (sc : L.Screen w c)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ sample w c a b N, isolated (L.eval n) (cutoff w (N^2)) := by
  filter_upwards [L.value_size ha hb] with N h n hn
  obtain ⟨m,e⟩ := mem_filter.mp hn
  have p := ((mem_window ha.le hb.le).mp m).1
  have np : 0 < n := by exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ a*(N:ℝ)) p
  exact sc.isolated_on e np (fun i => (h n m i).2)
end LargeGaps.Lines
