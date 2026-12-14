module

public import EpsNetsAnalysis.Transversals.Sample.Groups

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

open Mark

namespace Sample
variable {J I α ρ : Type} {R : ρ → α → Prop} {b M N : ℕ} {G : Chip A} {P : Finset A}

open Sparse
variable {g l n r : ℕ} {t ξ C β L δ : ℝ}

theorem slope_lt {x y : ℝ} (a : 0 < x) (l : x < y) (v : y < 1) :
    slope x < slope y := by
  have p := log_pos ((one_lt_inv₀ (a.trans l)).mpr v)
  have u := log_lt_log (inv_pos.mpr (a.trans l)) ((inv_lt_inv₀ (a.trans l) a).mpr l)
  exact (inv_lt_inv₀ (p.trans u) p).mpr u

/-- 在遗漏比例坐标上取有限开覆盖，避免门槛趋于零时网格失去一致性。 -/
theorem mesh {B ε : ℝ} (p : 0 ≤ B) (v : B < 1) (e : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (s : I → ℝ) (δ : ℝ),
      0 < δ ∧ δ ≤ 1/2 ∧ 2*δ ≤ ε ∧ (∀ i,0 < s i) ∧ (∀ i,s i < 1) ∧
      ∀ z : ℝ, 0 < z → z ≤ B → ∃ i, s i ≤ z+ε ∧ slope z ≤ (1-δ)*slope (s i) := by
  let K := Set.Icc (0:ℝ) B
  let d := min (ε/2) ((1-B)/2)
  have d0 : 0 < d := lt_min (by positivity) (by linarith)
  have dl : d ≤ ε/2 := min_le_left _ _
  have dr : d ≤ (1-B)/2 := min_le_right _ _
  let s : K → ℝ := fun z => z.val+d
  let w : K → ℝ := fun z => z.val+d/2
  have a (z : K) : 0 < w z := by unfold w;linarith [z.property.1]
  have m (z : K) : w z < s z := by unfold w s;linarith
  have h (z : K) : s z < 1 := by unfold s;linarith [z.property.2]
  let V : K → Set ℝ := fun z => Set.Ioo (s z - ε) (w z)
  have cover : K ⊆ ⋃ z,V z := by
    intro t ht
    apply Set.mem_iUnion.mpr
    refine ⟨⟨t,ht⟩,?_⟩
    change t+d-ε<t ∧ t<t+d/2
    constructor <;> linarith
  obtain ⟨T,f⟩ := isCompact_Icc.elim_finite_subcover V (fun _ => isOpen_Ioo) cover
  have get {z : ℝ} (k : z ∈ K) : ∃ i : T,z ∈ V i.val := by
    obtain ⟨i,g⟩ := Set.mem_iUnion.mp (f k)
    obtain ⟨j,b⟩ := Set.mem_iUnion.mp g
    exact ⟨⟨i,j⟩,b⟩
  obtain ⟨i,_⟩ := get (z:=0) ⟨le_rfl,p⟩
  have both (j : T) : ∀ᶠ t in 𝓝[>] (0:ℝ), slope (w j.val) < (1-t)*slope (s j.val) := by
    apply near_lt (f:=fun _ => slope (w j.val)) (g:=fun t => (1-t)*slope (s j.val))
      continuousAt_const ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
    simpa only [sub_zero,one_mul] using slope_lt (a j.val) (m j.val) (h j.val)
  have r : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min (1/2) (ε/2) :=
    near_lt (f:=id) (g:=fun _ => min (1/2) (ε/2)) continuousAt_id continuousAt_const
      (show (0:ℝ) < min (1/2) (ε/2) by positivity)
  obtain ⟨δ,x,y,l⟩ := (tiny_pos.and (r.and (eventually_all.mpr both))).exists
  refine ⟨T,inferInstance,⟨i⟩,fun j => s j.val,δ,x, (lt_min_iff.mp y).1.le,
    by linarith [(lt_min_iff.mp y).2],fun j => (a _).trans (m j.val),fun j => h _,?_⟩
  intro z z0 z1
  obtain ⟨j,g⟩ := get (z:=z) ⟨z0.le,z1⟩
  change s j.val-ε<z ∧ z<w j.val at g
  exact ⟨j,by linarith [g.1],(slope_lt z0 g.2 ((m _).trans (h _))).le.trans (l j).le⟩

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
