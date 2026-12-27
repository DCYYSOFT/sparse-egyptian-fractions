import Explicit.SortFour
namespace Explicit.Lattice.Rays
noncomputable section

def clamped (β i j k l : ℝ) := shape β (max i 0) (max j 0) (max k 0) (max l 0)
def density (β : ℝ) := network (clamped β)

theorem zero_shape (β i j k l : ℝ) (h : i ≤ 0) : clamped β i j k l = 0 := by
  have t : 0 ≤ max (max k 0-max l 0+max j 0) 0 := le_max_right _ _
  simp only [clamped,shape,max_eq_right h,add_zero,sub_zero,
    min_eq_left t,mul_zero,sub_self,zero_div]
  ring

theorem zero_moment (r : ℕ) (i j k l : ℤ) (h : i ≤ 0) : moment r i j k l = 0 := by
  have t : knot i = fun _ => 0 := by
    funext x
    simp only [knot,hinge,show (i-1+1-x).toNat = 0 by omega,Nat.cast_zero]
  have v : ∀ n y, delta (knot i) n y = 0 := by simp [delta,t]
  unfold moment quad expect
  simp only [v,zero_mul]
  apply Finset.sum_eq_zero
  intro d _
  have a := ordered_mul d r 0 (fun _ => 1)
  simp only [zero_mul] at a
  rw [a,zero_div]

theorem knot_order (r : ℕ) (i j k l M : ℤ) (p : 0 ≤ M)
    (a : i ≤ M) (b : j ≤ M) (c : k ≤ M) (d : l ≤ M) (t : i+j+k+l ≤ 2*(r:ℤ)) :
    |moment r i j k l-density (phase (i+j+k+l)) i j k l| ≤ 3*M := by
  let f := fun u v w z : ℤ => clamped (phase (i+j+k+l)) u v w z
  let P := fun u v w z : ℤ => u+v+w+z = i+j+k+l ∧
    u ≤ M ∧ v ≤ M ∧ w ≤ M ∧ z ≤ M ∧ moment r u v w z = moment r i j k l
  have e : density (phase (i+j+k+l)) i j k l = network f i j k l := by
    simp only [density,network,f,Int.cast_min,Int.cast_max]
  rw [e]
  refine network_order f i j k l P (fun y => |moment r i j k l-y| ≤ 3*M)
    ?_ ⟨rfl,a,b,c,d,rfl⟩ ?_ ?_ ?_
  · rintro u v w z ⟨g,_,_,_,h,j'⟩ x y z'
    unfold f
    rw [← j',← g]
    by_cases n : u ≤ 0
    · rw [zero_moment _ _ _ _ _ n,zero_shape _ _ _ _ _ (by exact_mod_cast n),sub_zero,abs_zero]
      positivity
    have m (k : ℤ) (o : 0 ≤ k) : max (k:ℝ) 0 = k := max_eq_left (by exact_mod_cast o)
    rw [clamped,m u (by omega),m v (by omega),m w (by omega),m z (by omega)]
    exact sorted_knot (by omega) x y z' (by exact_mod_cast h) (by omega)
  all_goals
    rintro u v w z ⟨g,h,j',k',l',m⟩
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [← m]
    unfold moment quad
    congr 1
    funext _ _
    ring
end
end Explicit.Lattice.Rays
