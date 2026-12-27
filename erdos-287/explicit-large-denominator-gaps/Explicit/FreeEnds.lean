import Explicit.RawMain
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {m j d : ℕ}
set_option maxRecDepth 8192

theorem free_one (p : 0 < j) (q : 0 < m) (o : Observable) :
    freeLayer o j m 1 = o.eval primeValue := by
  let y : Fin 1 → ℕ := Fin.cons m Fin.elim0
  have u : (m:ℝ) ≠ 0 := by positivity
  have a (k : Fin 1) : coords m y k = 1 := by
    have : k = 0 := Subsingleton.elim _ _
    simp [coords,y,this,div_self u]
  have b : good m y := fun k => by rw [a];norm_num
  have c (t : ℝ) (e : eps < t) (f : t < 1/2) : delta (profile j m t) 1 y = 1 := by
    unfold y
    rw [delta_cons]
    simp [delta,stepDiff,profile,ramp_zero p,div_self u,ramp_empty e (by linarith : t ≤ 1)]
  have v : (fun i => testAt j i univ (coords m y)) = primeValue := by
    funext i
    obtain ⟨r,s',t,w⟩ := supported i
    rw [← raw_eq,raw,c _ (r.trans_le s') t,c _ r (s'.trans_lt t)]
    have g : ¬ 1 ≤ upper i := by linarith
    simp [Mark.multiplicity,a,g,primeValue]
  rw [freeLayer,ordered_one,Nat.factorial_one,Nat.cast_one,div_one,mul_div_cancel₀ _ u]
  change free o j m y = _
  rw [free,ite_eq_left b,v]

theorem free_vanish (q : 0 < m) (o : Observable) (j : ℕ) (h : 2*10^70 < d) :
    freeLayer o j m d = 0 := by
  have e : ordered d m (free o j m) = ordered d m (fun _ => 0*(1:ℝ)) := by
    apply ordered_congr
    intro y _ t
    have a : ¬ good m y := by
      intro b
      have u := many_coords q t univ (fun k _ => (b k).le)
      rw [card_univ,Fintype.card_fin] at u
      have v : 2*(10:ℝ)^70 < d := by exact_mod_cast h
      linarith
    rw [free,ite_eq_right a,zero_mul]
  rw [freeLayer,e,ordered_mul,zero_mul,mul_zero,zero_div]
end
end Explicit.Lattice
