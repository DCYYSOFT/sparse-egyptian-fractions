import Explicit.BoxCommon
namespace Explicit.Products
open Real Finset Geometry
noncomputable section

def volumeAt (ws : List Segment) :=
  (ws.reverse.head?).elim 0 (fun v => average ws.dropLast (fun t => v.rho (1-t)) 0)

theorem volume_last (ws : List Segment) (w v : Segment) :
    volumeAt (ws ++ [w,v]) = sectionValue ws w v := by
  change volumeAt (ws ++ ([w] ++ [v])) = _
  rw [← List.append_assoc,volumeAt,List.reverse_append,List.dropLast_concat]
  rfl

namespace Mesh
variable (g : Mesh) {d : ℕ}

def segments (x : Fin d → g.cells) := List.ofFn fun i => g.cell (x i)
def volumeBox (x : Fin d → g.cells) := volumeAt (g.segments x)

theorem box_map (N : ℕ) (x : Fin d → g.cells) :
    g.box N x = (g.segments x).map (·.window N) := by
  simp [box,segments,Function.comp_def]

theorem last_pair (ws : List Segment) (h : 2 ≤ ws.length) :
    ∃ ts w v, ws = ts ++ [w,v] := by
  induction ws using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ws v _ =>
    induction ws using List.reverseRecOn with
    | nil => simp at h
    | append_singleton ts w _ => exact ⟨ts,w,v,by simp⟩

theorem box_section {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
    (m : onset H ≤ M) (a : Label k) (x : Fin d → g.cells) (lo : 2 ≤ d) (hi : d ≤ 2*10^70) :
    let N := scale M
    let u := D.endpoint a N D.start
    let v := D.endpoint a N D.stop
    |log N/(v-u)*(∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊,coeff (g.box N x) n) - g.volumeBox x| ≤
      1/√(log N) := by
  intro N u v
  have h : (g.segments x).length = d := by simp [segments]
  obtain ⟨ts,w,z,e⟩ := last_pair (g.segments x) (by omega)
  rw [volumeBox,box_map,e,volume_last]
  rw [e,List.length_append] at h
  exact D.design_e4 l m a ts w z (by simpa only [← h,List.length_cons,List.length_nil] using hi)
end Mesh
end
end Explicit.Products
