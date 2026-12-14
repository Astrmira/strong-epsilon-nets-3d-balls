module

public import EpsNetsAnalysis.Transversals.Wire.Chain

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

/-- 用正的小参数代替大基数的倒数。提取幂之后只需在零点比较系数。 -/
def DivBy (f : ℝ → ℝ) (m : ℕ) :=
  ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ ∀ t, f t = t^m*g t

def Lead (f : ℝ → ℝ) (m : ℕ) :=
  ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ 0 < g 0 ∧ ∀ t, f t = t^m*g t

variable {f g : ℝ → ℝ} {n : ℕ}

theorem tiny_pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin

theorem pos_near (u : ContinuousAt f 0) (p : 0 < f 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t :=
  (u.continuousWithinAt (s:=Set.Ioi 0)).tendsto.eventually (lt_mem_nhds p)

theorem near_lt (u : ContinuousAt f 0) (v : ContinuousAt g 0) (p : f 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t := by
  filter_upwards [pos_near (v.sub u) (sub_pos.mpr p)] with t h using sub_pos.mp h

theorem Lead.divBy (h : Lead f m) : DivBy f m := by
  obtain ⟨g,u,_,v⟩ := h
  exact ⟨g,u,v⟩

theorem Lead.constant (u : ContinuousAt f 0) (p : 0 < f 0) : Lead f 0 :=
  ⟨f,u,p,by simp⟩

theorem Lead.mul (h : Lead f m) (a : Lead g n) :
    Lead (fun t => f t*g t) (m+n) := by
  obtain ⟨p,c,x,u⟩ := h
  obtain ⟨q,d,y,v⟩ := a
  exact ⟨_,c.mul d,mul_pos x y,fun t => by
    change f t * g t = t^(m+n)*(p t*q t)
    rw [u,v,pow_add];ring⟩

theorem DivBy.mul (h : DivBy f m) (a : DivBy g n) :
    DivBy (fun t => f t*g t) (m+n) := by
  obtain ⟨p,c,u⟩ := h
  obtain ⟨q,d,v⟩ := a
  exact ⟨_,c.mul d,fun t => by
    change f t * g t = t^(m+n)*(p t*q t)
    rw [u,v,pow_add];ring⟩

theorem DivBy.sq (h : DivBy f m) : DivBy (fun t => (f t)^2) (m+m) := by
  simpa only [pow_two] using h.mul h

theorem Lead.sq (h : Lead f m) : Lead (fun t => (f t)^2) (m+m) := by
  simpa only [pow_two] using h.mul h

theorem Lead.pos (h : Lead f m) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  obtain ⟨p,c,x,u⟩ := h
  filter_upwards [tiny_pos,pos_near c x] with t a b
  rw [u]
  exact mul_pos (pow_pos a _) b

theorem DivBy.smaller (h : DivBy f m) (a : Lead g n) (lt : n < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t := by
  obtain ⟨p,c,u⟩ := h
  obtain ⟨q,d,y,v⟩ := a
  have l : 0 < m-n := by omega
  have b : ContinuousAt (fun t : ℝ => t^(m-n)*p t) 0 :=
    (continuousAt_id.pow _).mul c
  filter_upwards [tiny_pos,near_lt b d (by simpa [zero_pow l.ne'] using y)] with t x r
  rw [u,v,show m=n+(m-n) by omega,pow_add,mul_assoc]
  exact mul_lt_mul_of_pos_left r (pow_pos x _)

theorem DivBy.shift (h : DivBy f m) (a : k ≤ m) : DivBy f k := by
  obtain ⟨p,c,u⟩ := h
  refine ⟨fun t => t^(m-k)*p t,(continuousAt_id.pow _).mul c,fun t => ?_⟩
  rw [u,←mul_assoc,←pow_add,Nat.add_sub_of_le a]

theorem DivBy.add (h : DivBy f m) (a : DivBy g m) :
    DivBy (fun t => f t+g t) m := by
  obtain ⟨p,c,u⟩ := h
  obtain ⟨q,d,v⟩ := a
  exact ⟨_,c.add d,fun t => by
    change f t + g t = t^m*(p t+q t)
    rw [u,v,mul_add]⟩

end Wire

end
end EpsNets3D.Transversals.Switch
