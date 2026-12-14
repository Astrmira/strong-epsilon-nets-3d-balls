module

public import EpsNetsAnalysis.Transversals.Profile.Limit
public import EpsNetsAnalysis.Transversals.Sphere.Tables
public import EpsNetsAnalysis.Transversals.Wire.Oval
public import EpsNetsAnalysis.Transversals.Sample.Tiny

@[expose] public section

namespace EpsNets3D.Transversals.Profile
noncomputable section
open scoped Classical
open Finset

open Filter Topology Real Shallow Grid Switch.Wire
variable {α ρ : Type} {R : ρ → α → Prop} {N d r : ℕ} {t x y δ : ℝ}

/-- 一致上界用线性提升，下界用可在同一样本上独立选组的开关表。 -/
structure Family (R : ρ → α → Prop) (d : ℕ) : Prop where
  dim : 4 ≤ d
  lift : Lifted R d
  tables : Implements R (d/2-1)

theorem groups_pos (h : 4 ≤ d) : 0 < d/2-1 := by omega

theorem groups_real (h : 4 ≤ d) : (↑(d/2-1:ℕ):ℝ) = b d := by
  rw [Nat.cast_sub (by omega : 1 ≤ d/2),Nat.cast_one]
  rfl

theorem Family.infinite (u : Family R d) : Infinite α := by
  refine ⟨?_⟩
  intro h
  let _ := Fintype.ofFinite α
  obtain ⟨p,e,_⟩ := Sample.isolate u.tables (Fintype.card α+1)
  have a := Fintype.card_le_of_injective p e
  rw [Fintype.card_fin] at a
  omega

theorem halfspace_family (h : 4 ≤ d) : Family (affine (d:=d)) d :=
  ⟨h,plane_lift _,Sphere.plane_tables (groups_pos h) (by omega)⟩

theorem ball_family (h : 4 ≤ d) : Family (contains (d:=d-1)) d := by
  refine ⟨h,?_,Sphere.ball_tables (groups_pos h) (by omega)⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using ball_lift (d-1)

theorem unit_family (h : 4 ≤ d) : Family (unit (d:=d-1)) d := by
  refine ⟨h,?_,Sphere.unit_tables (groups_pos h) (by omega)⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using unit_lift (d-1)

theorem open_family (h : 4 ≤ d) : Family (openUnit (d:=d-1)) d := by
  refine ⟨h,?_,Sphere.open_tables (groups_pos h) (by omega)⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using open_unit_lift (d-1)

theorem ellipse_family : Family (ContinuousAxisEllipse2.contains (F:=ℝ)) 4 :=
  ⟨by decide,ellipses,ellipse_tables⟩

theorem touch_family : Family Omit.touches 4 :=
  ⟨by decide,Omit.touches_lift,touch_tables⟩

theorem quadrant_family : Family quadrant 4 := ⟨by decide,quadrant_lift,quadrant_tables⟩

end
end EpsNets3D.Transversals.Profile
