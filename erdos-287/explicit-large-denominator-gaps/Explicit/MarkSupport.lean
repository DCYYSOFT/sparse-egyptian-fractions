import Explicit.SelectBand
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m n j : ℕ} {i k : Entry}

theorem mark_support (u : 5 ≤ i.val) :
    s i+z i+upper i = 0.49645 ∧ s i < 0.245 ∧ 0.245 ≤ lower i := by
  obtain ⟨a,b,c,_⟩ := (intervals i).2.2.2.2 u
  have e : (first i:ℝ)+second i+hi i*100000 = 496450000 := by exact_mod_cast c
  have f : (2450:ℝ) ≤ lo i := by exact_mod_cast a
  have g : (lo i:ℝ) < hi i := by exact_mod_cast b
  have h : (10000000:ℝ) ≤ second i := by exact_mod_cast (intervals i).1
  unfold s z upper lower
  exact ⟨by linarith,by linarith,by linarith⟩

theorem skip_soft (q : Fine m) (u : 5 ≤ i.val) (p : n ∈ band m i)
    {x : ℝ} (a : Radius x) (h : x < 0.245) (j : ℕ) :
    stepDiff n (soft j m x) = soft j m x := by
  have t := (h.trans_le (mark_support u).2.2).trans ((band_iff q.pos u).mp p).1
  have e (l : ℕ) (v : n ≤ l) : profile j m x l = 0 :=
    ramp_empty a.pos (t.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr v) (by positivity)))
  funext l
  rw [stepDiff,soft,soft,e (n+l) (by omega),e (n+l+1) (by omega),add_zero,zero_div,sub_zero]

theorem skip_four (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val) {o : Entry}
    (u : 5 ≤ o.val) (p : n ∈ band m o) (j : ℕ) :
    prepend n (rawFour i k j m) = rawFour i k j m := by
  funext d y
  simp only [prepend,rawFour,fourth,delta_cons,
    skip_soft q u p (radius_s i) (mark_support a).2.1,
    skip_soft q u p (radius_z i) ((Mark.supported i).2.1.trans_lt (mark_support a).2.1),
    skip_soft q u p (radius_s k) (mark_support b).2.1,
    skip_soft q u p (radius_z k) ((Mark.supported k).2.1.trans_lt (mark_support b).2.1)]

theorem mark_room (q : Fine m) (a : 5 ≤ i.val) (b : 5 ≤ k.val)
    (p : n ∈ band m i) {l : ℕ} (t : l ∈ band m k) :
    room m (m-n-l) (s i) (z i) (s k) (z k) := by
  have z := band_small q a p
  have w := band_small q b t
  have y : (0:ℝ) < m := Nat.cast_pos.mpr q.pos
  have e := (div_le_iff₀ y).mp ((band_iff q.pos a).mp p).2
  have f := (div_le_iff₀ y).mp ((band_iff q.pos b).mp t).2
  rw [room,Nat.cast_sub (by omega : l ≤ m-n),Nat.cast_sub (by omega : n ≤ m)]
  unfold eps
  linarith only [e,f,y,congrArg (· * (m:ℝ)) (mark_support a).1,
    congrArg (· * (m:ℝ)) (mark_support b).1,(show 2*(n:ℝ) < m by exact_mod_cast z),(show 2*(l:ℝ) < m by exact_mod_cast w)]
end
end Explicit.Lattice.Rays
