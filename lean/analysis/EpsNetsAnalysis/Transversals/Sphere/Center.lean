module

public import EpsNetsAnalysis.Transversals.Sphere.Rotate
public import EpsNetsAnalysis.Transversals.Wire.Realize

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
def den (w : ℝ) (Z : Pt d) := 256 + w^2 * normSq Z

theorem den_pos (w : ℝ) (Z : Pt d) : 0 < den w Z := by
  have q : 0 ≤ normSq Z := sum_nonneg fun i _ => sq_nonneg _
  unfold den
  positivity

def center (w : ℝ) (Z : Pt d) : Pt (d+1) :=
  param (32*w/den w Z) (fun i => (2*w^2/den w Z)*Z i)

theorem norm_adjoin (a : ℝ) (x : Pt d) : normSq (param a x) = a^2 + normSq x := by
  rw [normSq,Fin.sum_univ_succ]
  simp only [param,Fin.cons_zero,Fin.cons_succ,normSq]

theorem dot_adjoin (a b : ℝ) (x y : Pt d) :
    inner (param a x) (param b y) = a*b + inner x y := by
  rw [inner,Fin.sum_univ_succ]
  simp only [param,Fin.cons_zero,Fin.cons_succ,inner]

theorem center_norm (w : ℝ) (Z : Pt d) : normSq (center w Z) = w^2*(4/den w Z) := by
  have p := (den_pos w Z).ne'
  unfold center
  rw [norm_adjoin,←itself (fun i => _),scale,scale_right,itself]
  field_simp
  unfold den
  ring

def unitQuery (w : ℝ) (Z : Pt d) : Ball (d+1) := ⟨center w Z,1,by norm_num,false⟩

theorem at_origin (w : ℝ) (Z : Pt d) :
    contains (unitQuery w Z) 0 ↔ w^2*(4/den w Z) < 1 := by
  have h (x : Pt (d+1)) : sqDist 0 x=normSq x := by simp [sqDist,normSq]
  simp [contains,unitQuery,h,center_norm]

theorem unit_test (w a : ℝ) (V Z : Pt d) (p : normSq V=1) :
    contains (unitQuery w Z) (param a V) ↔
    a^2+w^2*((1-inner V Z)*(4/den w Z)) < a*w*(64/den w Z) := by
  have h (x y : Pt (d+1)) :
      sqDist x y = normSq x + normSq y - 2*inner x y := by
    rw [norm_expand,inner,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [contains,unitQuery,h,center_norm,norm_adjoin,p,Bool.false_eq_true,false_and,or_false]
  unfold center
  rw [dot_adjoin,scale_right]
  simp only [div_eq_mul_inv]
  constructor <;> intro l <;> linarith

variable {w : ℝ → ℝ} {Z : ℝ → Pt d}

theorem den_cont (p : Continuous w) (u : ∀ i,ContinuousAt (fun t => Z t i) 0) :
    ContinuousAt (fun t => den (w t) (Z t)) 0 :=
  continuousAt_const.add ((p.continuousAt.pow 2).mul (norm_at u))

theorem origin_near (p : Continuous w) (e : w 0=0) (u : ∀ i,ContinuousAt (fun t => Z t i) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), contains (unitQuery (w t) (Z t)) 0 := by
  have c : ContinuousAt (fun t => w t ^ 2*(4/den (w t) (Z t))) 0 :=
    (p.continuousAt.pow 2).mul (continuousAt_const.div (den_cont p u) (den_pos _ _).ne')
  filter_upwards [near_lt (g:=fun _ => 1) c continuousAt_const (by simp [e])] with t l
  exact (at_origin _ _).mpr l

end Sphere

end Wire

end
end EpsNets3D.Transversals.Switch
