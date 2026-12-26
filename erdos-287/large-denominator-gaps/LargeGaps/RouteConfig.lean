import LargeGaps.CommonCycle
import LargeGaps.RouteScale
namespace LargeGaps.Design
open Finset Filter Route
open scoped SchwartzMap Classical
noncomputable section
variable {h m g : ℕ} {L : Lines (Fin h)} {a b δ r η : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

theorem route_config (ψ : 𝓢(ℝ,ℂ)) (hr : r < 3/11) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ f : D.Paths N, D.mass N f ≠ 0 →
      ∃ C : Config N ((N:ℝ)^r) ((N:ℝ)^(2*δ+2*η)) ((N:ℝ)^(1+2*η)),
        ∀ T : ℕ, 0 < T → inCycle ψ N T → D.common N ⌊(N:ℝ)^r⌋₊ T →
          C.actual ψ - C.main ψ =
          (∑ n ∈ Ioc 0 T, D.response e v N f n * ψ ((n:ℝ)/N)) -
          ∑ n ∈ Ioc 0 T, D.response e v N f n * ((N:ℂ)/T * ∫ x : ℝ, ψ x) := by
  let R := D.route e
  have u := route_scale he (by linarith [D.upper] : 2*δ+4*r < 2) (L.pos R.i) (L.B R.i) (modulus D.w)
  filter_upwards [u,eventually_gt_atTop 1] with N bound hn f nz
  obtain ⟨p,s⟩ := mem_Icc.mp (paired_size (D.narrow_part 2) hn f nz)
  obtain ⟨sh,sz,cq,cf⟩ := bound _ ((Nat.cast_le.mpr s).trans (Nat.floor_le (by positivity)))
  have un : ∀ x ∈ Icc 1 ⌊(N:ℝ)^r⌋₊, ‖innerWeight v.v N x‖ ≤ 1 :=
    fun x hx => inner_norm v hn x (mem_Icc.mp hx).1
  refine ⟨⟨L.A R.i,pathMod f,L.B R.i,R.routes f ⌊(N:ℝ)^r⌋₊,fun m => R.residue f m,
    innerWeight v.v N,innerWeight v.v N,innerWeight v.v N,innerWeight v.v N,
    L.pos R.i,Nat.mul_pos (modulus_pos _) p,sh,sz,filter_subset _ _,cq,cf,
    fun _ hm => R.route_unit f hm,un,un,un,un⟩,?_⟩
  intro T tp cyc com
  exact congrArg₂ (· - ·)
    (R.four_actual f (innerWeight v.v N) (P := ⌊(N:ℝ)^r⌋₊) ψ cyc).symm
    (R.four_main f (innerWeight v.v N) ψ N tp (D.common_path e com f)).symm
end
end LargeGaps.Design
