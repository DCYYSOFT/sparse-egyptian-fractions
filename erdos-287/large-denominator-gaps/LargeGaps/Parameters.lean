import LargeGaps.Base
namespace LargeGaps

structure Parameters (c : ℝ) where
  g : ℕ
  m : ℕ
  r : ℝ
  δ : ℝ
  step : ℝ
  hm : 0 < m
  hg : 2*m ≤ g
  ratio : 11*m < 3*g
  window : (g : ℝ) < (1+c)*m
  rl : 1/4 < r
  ru : r < 3/11
  odds : (1/r)*m < g
  dp : 0 < δ
  du : δ < 1/8
  first : (1+11*r)/4+2*δ < 1
  second : 7*r/2+5*δ/2 < 1
  sp : 0 < step
  near : 1 < c * step * m
  far : step * ((g : ℝ)-m) < 1

theorem parameters {c : ℝ} (hc : 8/3 < c) : Nonempty (Parameters c) := by
  have pos : 0 < 3*c-8 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(3*c-8))
  have one := (div_lt_iff₀ pos).mp hn
  have np : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n from lt_trans (by positivity) hn)
  let m := 3*n
  let g := 11*n+1
  have hm : 0 < m := by unfold m; omega
  have hg : 0 < g := by unfold g; omega
  have big : 11*m < 3*g := by unfold m g; omega
  have sm : g ≤ 4*m := by unfold g m; omega
  have sub : 2*m ≤ g := by omega
  have upper : (g : ℝ) < (1+c)*m := by
    unfold m g
    push_cast
    linarith
  have gr : (0 : ℝ) < g := by positivity
  have mr : (0 : ℝ) < m := by positivity
  have p : (1:ℝ)/4 ≤ m/(g:ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) gr]
    linarith [show (g : ℝ) ≤ 4*m by exact_mod_cast sm]
  have q : (m:ℝ)/g < 3/11 := by
    rw [div_lt_div_iff₀ gr (by norm_num)]
    linarith [show 11*(m:ℝ) < 3*g by exact_mod_cast big]
  obtain ⟨r,hr,hu⟩ := exists_between q
  have hl := p.trans_lt hr
  have hp : 0 < r := by linarith
  have odd : 1/r*(m : ℝ) < g := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    linarith [(div_lt_iff₀ gr).mp hr]
  have gs : (0:ℝ) < g-(m:ℝ) := by
    linarith [show 2*(m : ℝ) ≤ g by exact_mod_cast sub]
  have win : (g : ℝ)-m < c*m := by linarith
  obtain ⟨d,hd,he⟩ := exists_between (one_div_lt_one_div_of_lt gs win)
  have u := (div_lt_iff₀ (gs.trans win)).mp hd
  have v := (lt_div_iff₀ gs).mp he
  refine ⟨⟨g,m,r,(3-11*r)/16,d,hm,sub,big,upper,hl,hu,odd,?_,?_,?_,?_,?_,?_,v⟩⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · exact lt_trans (one_div_pos.mpr (gs.trans win)) hd
  · linarith

end LargeGaps
