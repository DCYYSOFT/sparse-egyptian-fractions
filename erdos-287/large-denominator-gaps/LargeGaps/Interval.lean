import LargeGaps.Output
namespace LargeGaps
open Filter
theorem inside {N x n c d η M R : ℝ} (nc : 0 < c) (nn : 0 ≤ N)
    (xx : 0 ≤ x) (dd : d < 1) (dist : 1+η < c*d) (et : 0 < η) (mp : 0 < M)
    (lower : (1+η/4)/M*N < n) (upper : n ≤ (1+η/2)/M*N)
    (rp : 0 ≤ R) (cap : R+1 ≤ η/2*N) (eq : d*x = M*n+R) :
    N ≤ x ∧ x+1 ≤ c*N ∧ N/(1+M) ≤ n := by
  rw [div_mul_eq_mul_div,div_lt_iff₀ mp] at lower
  rw [div_mul_eq_mul_div,le_div_iff₀ mp] at upper
  have z : N < M*n := by linarith [mul_nonneg et.le nn]
  have np : 0 < n := pos_of_mul_pos_right (nn.trans_lt z) mp.le
  have dp : 0 < d := pos_of_mul_pos_right (by linarith : 0 < c*d) nc.le
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right dd.le xx]
  · apply le_of_mul_le_mul_left _ dp
    linarith [mul_le_mul_of_nonneg_right dist.le nn]
  · rw [div_le_iff₀ (by positivity)]
    linarith

namespace Frame
variable {s : Frame} {u K : ℕ} {c η : ℝ}

theorem Root.window (r : s.Root u) (kp : 0 < K) (cp : 0 < c) (et : 0 < η)
    (layout : ∀ e ∈ s.E, sep s K e.1 e.2 < 1 ∧ 1+η < c*sep s K e.1 e.2) :
    ∃ a b C : ℝ, 0 < a ∧ a < b ∧ 1 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, a*N < n → (n:ℝ) ≤ b*N →
      ∀ e ∈ s.E, (s.F e.1 u n).Prime → (s.F e.2 u n).Prime →
        Good c C N (s.Out u e n) := by
  let M := (K:ℝ)*s.P
  have p := s.Ppos
  have mp : 0 < M := by unfold M; positivity
  refine ⟨(1+η/4)/M,(1+η/2)/M,1+M,by positivity,
    div_lt_div_of_pos_right (by linarith) mp,by linarith,?_⟩
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (((K:ℝ)*u+K+1)/(η/2))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro n lo hi
  rintro ⟨i,j⟩ he fi fj
  have h : 0 < i ∧ i < j ∧ j < s.h := s.ok _ he
  obtain ⟨ip,ij,jh⟩ := h
  have pi := s.bpos ip (ij.trans jh)
  have cap : (K:ℝ)*u+K/s.b i+1 ≤ η/2*N := by
    have a := (div_lt_iff₀ (by positivity : 0 < η/2)).mp (h₀.trans_le (Nat.cast_le.mpr hN))
    have e : (1:ℝ) ≤ s.b i := by exact_mod_cast pi
    linarith [div_le_self (Nat.cast_nonneg (α := ℝ) K) e]
  have eq : sep s K i j * s.Out u (i,j) n = M*n + ((K:ℝ)*u+K/s.b i) := by
    rw [r.scaling he]
    unfold M
    ring
  obtain ⟨l,d,w⟩ := inside cp (Nat.cast_nonneg N) (Nat.cast_nonneg (s.Out u (i,j) n))
    (layout _ he).1 (layout _ he).2 et mp lo hi (by positivity) cap eq
  have large (x) (xp : 0 < x) (xh : x < s.h) : (N:ℝ)/(1+M) ≤ s.F x u n := by
    apply w.trans
    exact_mod_cast (show n ≤ s.F x u n from
      (Nat.le_mul_of_pos_left n (s.Apos xp xh)).trans (Nat.le_add_right _ _))
  exact ⟨by exact_mod_cast l,d,⟨_,fi,(r.divides he n).1,large i ip (ij.trans jh)⟩,
    ⟨_,fj,(r.divides he n).2,large j (ip.trans ij) jh⟩⟩
end Frame
end LargeGaps
