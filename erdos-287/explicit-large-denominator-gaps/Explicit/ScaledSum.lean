import Explicit.SlabProduct
namespace Explicit.Products
open Real Finset
noncomputable section
variable {N n p : ℕ} {l u x : ℝ}
def band (l u x : ℝ) := Ioc ⌊l/x⌋₊ ⌊u/x⌋₊
def totalBand (ws : List Window) (l u x : ℝ) := ∑ n ∈ band l u x, coeff ws n

theorem mem_band (a : 0 < l) (b : 0 < u) (c : 0 < x) :
    n ∈ band l u x ↔ l < x*n ∧ x*n ≤ u := by
  rw [band,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),
    div_lt_iff₀ c,le_div_iff₀ c,mul_comm x]

theorem band_dvd (ws : List Window) (a : 0 < l) (b : 0 < u) (c : 0 < x) (d : 0 < p) :
    totalBand ws l u (x*p) = ∑ n ∈ band l u x with p ∣ n, coeff ws (n/p) := by
  have e (m : ℕ) : m ∈ band l u (x*p) ↔ p*m ∈ band l u x := by
    rw [mem_band a b (by positivity),mem_band a b c,Nat.cast_mul,mul_assoc]
  unfold totalBand
  apply sum_bij (fun m _ => p*m)
  · exact fun m i => mem_filter.mpr ⟨(e m).mp i,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left d h
  · intro n i
    obtain ⟨j,m,rfl⟩ := mem_filter.mp i
    exact ⟨m,(e m).mpr j,rfl⟩
  · intro m _
    rw [Nat.mul_div_cancel_left _ d]

theorem band_step (w : Segment) (ws : List Window) (z : (0:ℝ) < N)
    (a : 0 < l) (b : 0 < u) (c : 0 < x) :
    totalBand (w.window N :: ws) l u x =
    ∑ p ∈ w.points N, totalBand ws l u (x*p) := by
  classical
  have e (n : ℕ) (i : n ∈ band l u x) :
      n.primeFactors.filter (accepts (w.window N)) = (w.points N).filter (· ∣ n) := by
    have j : n ≠ 0 := (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp i).1).ne'
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,w.mem z,accepts]
    tauto
  unfold totalBand
  simp_rw [coeff_cons]
  trans ∑ n ∈ band l u x, ∑ p ∈ w.points N, if p ∣ n then coeff ws (n/p) else 0
  · exact sum_congr rfl fun n i => by rw [e n i,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun p i => by
    simpa only [sum_filter,totalBand] using (band_dvd ws a b c ((w.mem z).mp i).1.pos).symm
end
end Explicit.Products
