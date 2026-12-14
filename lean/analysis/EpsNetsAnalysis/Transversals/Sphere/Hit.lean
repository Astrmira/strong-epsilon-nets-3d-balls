module

public import EpsNetsAnalysis.Transversals.Sphere.Part

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

namespace Sphere
open Profile
variable {d b : ℕ}

open Shallow
variable {J : Type} [Fintype J] {G : Chip A} {c : Code A}

theorem ball_iff (h : 0 < b) (u : Fits c G)
    (a : Fin b ↪ J) (x : A) (y : Fin b → A) (j : J) (z : A) (i : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      contains (unitQuery (c.base x t) (selector (target c a y t)))
        (param (c.site z i t) (curve b (ordinate c j (G.move z) t))) ↔
          ∃ k, j=a k ∧ z ∈ G.hit x (y k) := by
  let s := target c a y
  let v := ordinate c j (G.move z)
  let D := fun t => den (c.base x t) (selector (s t))
  let f := fun t => 64 / D t
  let g := fun t => ((denom b (v t))⁻¹ * factor (s t)) * (4 / D t)
  have sc : ∀ i,Continuous (fun t => s t i) := target_cont _ _ _
  have sp : ∀ i,0 < s 0 i := target_pos _ _ _
  have vc : Continuous v := ordinate_cont _ _ _
  have dc : ContinuousAt D 0 := den_cont (c.base_cont x)
    (Z:=fun t => selector (s t)) (selector_cont (s:=s) sc sp)
  have fc : ContinuousAt f 0 := continuousAt_const.div dc (den_pos _ _).ne'
  have gc : ContinuousAt g 0 :=
    (((denom_cont b vc).continuousAt.inv₀ (denom_pos _ _).ne').mul
      (factor_cont (s:=s) sc sp)).mul (continuousAt_const.div dc (den_pos _ _).ne')
  have fp : 0 < f 0 := div_pos (by norm_num) (den_pos _ _)
  have fl : f 0 < 1 := by norm_num [f,D,den]
  have gp : 0 < g 0 :=
    mul_pos (mul_pos (inv_pos.mpr (denom_pos _ _)) (factor_pos h sp))
      (div_pos (by norm_num) (den_pos _ _))
  have sep (k : Fin b) (n : j ≠ a k) : v 0 ≠ s 0 k := by
    simp only [v,s,target,ordinate_zero]
    exact offsets.ne n
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ),
      c.test x z i f (fun t => loss (s t) (v t)*g t) t ↔
        ∃ k,j=a k ∧ z ∈ G.hit x (y k) := by
    by_cases e : ∃ k,j=a k
    · obtain ⟨k,r⟩ := e
      let U := univ.erase k
      have n : 0 < part U (s 0) (v 0) :=
        part_pos fun l hl => sep l fun q => (mem_erase.mp hl).1 (a.injective (q.symm.trans r))
      have ct := (part_cont (s:=s) U sc vc).continuousAt.mul gc
      have l := u.active x (y k) z i fc fp fl ct (mul_pos n gp)
      have de (t : ℝ) : v t - s t k = c.signal (G.move z) t - c.signal (y k) t := by
        simp only [v,s,target,ordinate,r,add_sub_add_left_eq_sub]
      have eq : (∃ l,j=a l ∧ z ∈ G.hit x (y l)) ↔ z ∈ G.hit x (y k) := by
        refine ⟨?_,fun m => ⟨k,r,m⟩⟩
        rintro ⟨l,p,w⟩
        rwa [a.injective (p.symm.trans r)] at w
      filter_upwards [l] with t l
      rw [eq]
      unfold Code.test at l ⊢
      dsimp only at l ⊢
      rw [part_split _ _ k,de,mul_assoc ((c.signal (G.move z) t - c.signal (y k) t)^2)]
      exact l
    have p : 0 < part univ (s 0) (v 0) := part_pos fun l _ => sep l (fun q => e ⟨l,q⟩)
    have ct := (part_cont (s:=s) univ sc vc).continuousAt.mul gc
    exact (c.inactive x z i fc fl ct (mul_pos p gp)).mono
      fun _ l => iff_of_false l (fun ⟨k,r,_⟩ => e ⟨k,r⟩)
  have p := eventually_all.mpr (fun k => pos_near (sc k).continuousAt (sp k))
  filter_upwards [w,p] with t r l
  rw [unit_test _ _ _ _ (curve_norm h _),selector_dot h l]
  unfold Code.test at r
  simpa only [f,g,D,v,s,mul_assoc] using r

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
