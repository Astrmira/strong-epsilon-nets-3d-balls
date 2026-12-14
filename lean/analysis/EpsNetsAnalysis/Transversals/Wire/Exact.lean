module

public import EpsNetsAnalysis.Transversals.Wire.Signal
public import EpsNetsAnalysis.Transversals.Wire.Test

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

variable {x y z : A} {G : Chip A} {c : Code A} {f g : ℝ → ℝ}

/-- 在选中组上，纵向损失是输出差平方乘以零点严格正的连续因子。 -/
theorem Fits.active (u : Fits c G) (x y z : A) (i : ℕ)
    (cf : ContinuousAt f 0) (p : 0 < f 0) (a : f 0 < 1) (cg : ContinuousAt g 0) (q : 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (c.test x z i f
      (fun t => (c.signal (G.move z) t - c.signal y t)^2 * g t) t ↔ z ∈ G.hit x y) := by
  have b := Lead.constant cg q
  by_cases h : z ∈ G.hit x y
  · obtain ⟨l,e⟩ := u.yes _ _ _ h
    have v := c.signal_div (x:=G.move z) (y:=y) (k:=2*c.h z-2*c.h x+1)
      (fun j r => by have := e j r;omega)
    exact (c.accept i l cf p (v.sq.mul b.divBy) (by unfold Code.level;omega)).mono
      fun _ m => iff_of_true m h
  rcases le_or_gt (c.h z) (c.h x) with l|l
  · have n := c.low (x:=x) (z:=z) (g:=fun t =>
        (c.signal (G.move z) t-c.signal y t)^2*g t) i l cf a
        (b.pos.mono fun _ d => mul_nonneg (sq_nonneg _) d.le)
    exact n.mono fun _ m => iff_of_false m h
  obtain ⟨j,hj,d⟩ := u.no _ _ _ h l
  obtain ⟨r,hr,v⟩ := c.signal_square hj
  exact (c.reject (x:=x) (z:=z) i cf (v.mul b) (by unfold Code.level;omega)).mono
    fun _ m => iff_of_false m h

/-- 未选组的纵向损失在零点严格为正。 -/
theorem Code.inactive (c : Code A) (x z : A) (i : ℕ)
    (cf : ContinuousAt f 0) (a : f 0 < 1) (cg : ContinuousAt g 0) (q : 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬c.test x z i f g t := by
  have b := Lead.constant cg q
  rcases le_or_gt (c.h z) (c.h x) with l|l
  · exact c.low i l cf a (b.pos.mono fun _ d => d.le)
  exact c.reject i cf b (by unfold Code.level;omega)

end Wire

end
end EpsNets3D.Transversals.Switch
