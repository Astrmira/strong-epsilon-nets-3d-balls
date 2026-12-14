module

public import EpsNetsAnalysis.Transversals.Sphere.Poly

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

def radius (b : ℕ) := √(1-1/inner (normal b) (normal b))

theorem radius_pos (h : 0 < b) : 0 < radius b := by
  have a := normal_large h
  exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (zero_lt_one.trans a)).mpr a))

def curve (b : ℕ) (u : ℝ) : Pt (2*b) :=
  fun i => (radius b)⁻¹ * trim (normal b) (point b u) i

theorem curve_norm (h : 0 < b) (u : ℝ) : normSq (curve b u) = 1 := by
  have a := normal_large h
  have v : 0 < 1 - 1/inner (normal b) (normal b) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans a)).mpr a)
  have e : radius b ^ 2 = 1 - 1/inner (normal b) (normal b) := sq_sqrt v.le
  have t := (radius_pos h).ne'
  unfold curve
  rw [←itself,scale,scale_right,trim_dot _ _ _ a (normal_nonneg _),
    point_norm,normal_dot,one_mul,←e]
  field_simp

def factor (s : Fin b → ℝ) :=
  inner (normal b) (normal b) / inner (normal b) (poly s)

def selector (s : Fin b → ℝ) : Pt (2*b) :=
  fun i => -(radius b * factor s) * trim (normal b) (poly s) i

theorem factor_pos (h : 0 < b) {s : Fin b → ℝ} (q : ∀ i,0 < s i) :
    0 < factor s := div_pos (zero_lt_one.trans (normal_large h)) (poly_positive q)

/-- 归一化后的线性泛函精确产生所选各根的平方乘积。 -/
theorem selector_dot (h : 0 < b) {s : Fin b → ℝ} (q : ∀ i,0 < s i) (u : ℝ) :
    1 - inner (curve b u) (selector s) = loss s u * ((denom b u)⁻¹ * factor s) := by
  have t := normal_large h
  have a := (zero_lt_one.trans t).ne'
  have r := (radius_pos h).ne'
  have p := (poly_positive q).ne'
  unfold curve selector factor
  rw [scale,scale_right,trim_dot _ _ _ t (normal_nonneg _),
    normal_dot,swap (point b u),poly_dot]
  field_simp
  ring

variable {s : ℝ → Fin b → ℝ}

theorem factor_cont (t : ∀ i, Continuous (fun r => s r i)) (q : ∀ i,0 < s 0 i) :
    ContinuousAt (fun r => factor (s r)) 0 := by
  have e := inner_cont (x:=fun _ => normal b) (y:=fun r => poly (s r))
    (fun _ => continuous_const) (poly_cont t)
  exact continuousAt_const.div e.continuousAt (poly_positive q).ne'

theorem selector_cont (t : ∀ i, Continuous (fun r => s r i)) (q : ∀ i,0 < s 0 i)
    (j : Fin (2*b)) : ContinuousAt (fun r => selector (s r) j) 0 := by
  have e := trim_cont (a:=normal b) (x:=fun r => poly (s r)) (poly_cont t) j
  exact (continuousAt_const.mul (factor_cont t q)).neg.mul e.continuousAt

theorem denom_cont (b : ℕ) {u : ℝ → ℝ} (c : Continuous u) :
    Continuous (fun t => denom b (u t)) := (continuous_const.add (c.pow 2)).pow _

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
