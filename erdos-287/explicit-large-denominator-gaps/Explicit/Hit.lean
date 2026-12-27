import Explicit.Placement
namespace Explicit.Geometry.Placement
open Finset
variable {k K N : ℕ} (S : Placement k K)

def value (U : ℕ) (a : Label k) := (S.v a*U+1) / localProduct S.D a

def compatible (U : ℕ) := ∀ a, localProduct S.D a ∣ S.v a*U+1

theorem value_spec {U : ℕ} (h : S.compatible U) (a : Label k) :
    localProduct S.D a * S.value U a = S.v a*U+1 := Nat.mul_div_cancel' (h a)

theorem hit {U : ℕ} (h : S.compatible U)
    (hN : 120000000 ≤ N) (lo : N < K*U) (hi : (K:ℝ)*U ≤ 1.000000075*N)
    (e : Edge k) (a : (S.value U (left e)).Prime) (b : (S.value U (right e)).Prime) :
    Adjacent N ((2*K)^(8*k)) := by
  have pk := S.pos
  have p := product_identity (S.right_dvd e)
    (dvd_prod_of_mem S.D (left_mem e)) (S.split_diff e) (S.value_spec h (left e))
  have q := product_identity' (S.left_dvd e)
    (dvd_prod_of_mem S.D (right_mem e)) (S.split_diff e) (S.value_spec h (right e))
  exact pair S.pos e.property.1 e.property.2 (S.near_center (left e)) (S.near_center (right e))
    hN lo hi p q (by positivity)
    (multiplier_limit S.D_pos S.D_bound pk (left_mem e) (S.bounds _).2 _)
    (multiplier_limit S.D_pos S.D_bound pk (right_mem e) (S.bounds _).2 _) a b

theorem unordered_hit {U : ℕ} (h : S.compatible U)
    (hN : 120000000 ≤ N) (lo : N < K*U) (hi : (K:ℝ)*U ≤ 1.000000075*N)
    {x y : Label k} (e : linked x.1 y.1)
    (a : (S.value U x).Prime) (b : (S.value U y).Prime) :
    Adjacent N ((2*K)^(8*k)) := by
  obtain ⟨r|r,t⟩ := orientations _ _ e
  · exact S.hit h hN lo hi ⟨(x,y),e,r⟩ a b
  · exact S.hit h hN lo hi ⟨(y,x),t,r⟩ b a
end Explicit.Geometry.Placement
