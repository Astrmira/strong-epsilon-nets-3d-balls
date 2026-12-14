module

public import EpsNetsAnalysis.Transversals.Sphere.Curve
public import EpsNetsAnalysis.Transversals.Sphere.Center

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

/-- 未选组的全部因子都非零。选中组恰好去掉一个因子。 -/
def part (U : Finset (Fin b)) (s : Fin b → ℝ) (u : ℝ) := ∏ i ∈ U,(u-s i)^2

theorem part_pos {U : Finset (Fin b)} {s : Fin b → ℝ} {u : ℝ}
    (q : ∀ j ∈ U,u ≠ s j) : 0 < part U s u :=
  prod_pos fun i hi => sq_pos_of_ne_zero (sub_ne_zero.mpr (q i hi))

theorem part_cont {s : ℝ → Fin b → ℝ} {u : ℝ → ℝ} (U : Finset (Fin b))
    (p : ∀ j,Continuous (fun t => s t j)) (v : Continuous u) :
    Continuous (fun t => part U (s t) (u t)) :=
  continuous_finsetProd _ fun i _ => (v.sub (p i)).pow 2

theorem part_split (s : Fin b → ℝ) (u : ℝ) (k : Fin b) :
    loss s u = (u-s k)^2*part (univ.erase k) s u :=
  (mul_prod_erase univ (fun j => (u-s j)^2) (mem_univ k)).symm

def target (c : Code A) (a : Fin b ↪ J) (y : Fin b → A) (t : ℝ) (k : Fin b) :=
  ordinate c (a k) (y k) t

theorem target_cont (c : Code A) (a : Fin b ↪ J) (y : Fin b → A) (k : Fin b) :
    Continuous (fun t => target c a y t k) := ordinate_cont _ _ _

theorem target_pos (c : Code A) (a : Fin b ↪ J) (y : Fin b → A) (k : Fin b) :
    0 < target c a y 0 k := by simp only [target,ordinate_zero];exact offset_pos _

theorem group_origin (c : Code A) (a : Fin b ↪ J) (x : A) (y : Fin b → A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), contains (unitQuery (c.base x t) (selector (target c a y t))) 0 :=
  origin_near (c.base_cont _) (c.base_zero _)
    (selector_cont (s:=target c a y) (target_cont _ _ _) (target_pos _ _ _))

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
