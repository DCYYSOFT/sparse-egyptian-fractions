import Explicit.Section
import LargeGaps.Pin
namespace Explicit.Design
open Geometry Finset LargeGaps Real
noncomputable section
variable {k H d p M n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def removed (e : Order k H d) (N n : ℕ) :=
  LargeGaps.sieveSum (LargeGaps.off e (D.reduced n)) (D.sectionAt l e) (log N)⁻¹

set_option maxRecDepth 8192
theorem strip_rough (m : onset H ≤ M) (a : Label k) (h : rough (scale M) (D.F n a)) :
    Rough (scale M) (1/10^70) (D.reduced n a) := by
  intro q t
  have g := Nat.primeFactors_mono (strip_dvd D.forbidden _) (D.positive n a).ne' t
  have u : 0 < (scale M:ℝ) := (exp_pos _).trans (onset_lower m)
  have v : 0 < (q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors g).pos
  rw [← log_lt_log_iff (by positivity) v,log_rpow u]
  exact (lt_div_iff₀ (D.log_pos_scale m)).mp (h q g)

set_option maxRecDepth 8192
theorem remove_rough (m : onset H ≤ M) (e : Order k H d)
    (h : ∀ i, rough (scale M) (D.F n (e (.inr i)))) :
    D.sieveSum l (scale M) n = D.removed l e (scale M) n := by
  rw [D.sieve_eq,removed]
  refine pin_sieve e _ (by have := (onset_room D.large m).1;omega)
    (by norm_num : (0:ℝ) < 1/10^70) (fun _ => strip_positive _ _)
    (fun i => D.strip_rough m _ (h i)) _ _ ?_ ?_
  · intro r nz i
    have v : r i < unitLength H * cutoff H := lt_of_not_ge fun u => nz (D.beyond l i u)
    exact v.le.trans ((small_coordinate D.dim_pos l).trans (by norm_num))
  · intro r u
    rw [sectionAt,join_id e r u]

theorem remove_prime (m : onset H ≤ M) (a : Label k) (h : n ∈ D.grid (scale M))
    (t : (D.F n a).Prime) :
    D.sieveSum l (scale M) n = D.removed l (D.oneOrder a) (scale M) n := by
  apply D.remove_rough l m
  intro i
  rw [D.right_one]
  exact D.prime_rough m (mem_filter.mp h).1 t
end
end Explicit.Design
