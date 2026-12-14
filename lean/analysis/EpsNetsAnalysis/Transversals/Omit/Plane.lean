module

public import EpsNetsAnalysis.Transversals.Omit.Root

@[expose] public section

namespace EpsNets3D.Transversals.Omit
noncomputable section
open scoped Classical
open Finset


open Grid Shallow Real
variable {α ρ : Type} {R : ρ → α → Prop} {N k m r : ℕ}

def Touch := {C : ContinuousAxisEllipse2 ℝ // C.al*C.cx^2=C.rSq ∧ C.bt*C.cy^2=C.rSq}
def touches (C : Touch) (p : ℝ × ℝ) := C.val.contains p

theorem sublift {τ : Type} (h : Lifted R k) (f : τ → ρ) :
    Lifted (fun B x => R (f B) x) k := by
  obtain ⟨A,c,p,g⟩ := h
  exact ⟨A,c,p,fun Q => g (f Q)⟩

theorem touches_lift : Lifted touches 4 :=
  sublift ellipses (fun C : Touch => C.val)

def plane (A s x t : ℝ) := A^2*(t-s)^2 < (2*A*x-x^2)*(1+s)^2

theorem plane_test {x A t s : ℝ} (p : 0 < x) (h : 0 < A) (q : 0 ≤ s ∧ s ≤ 1/4)
    (_ : 0 ≤ t ∧ t ≤ 1/4) :
    (x ≤ A → 4*A*(t-s)^2 < x → plane A s x t) ∧
    (plane A s x t → x < 2*A ∧ A*(t-s)^2 < 4*x) := by
  have l : 1 ≤ (1+s)^2 := by nlinarith [q.1]
  have u : (1+s)^2 ≤ 2 := by nlinarith [q.1,q.2]
  have f := mul_pos p h
  unfold plane
  constructor
  · intro a b
    have y : 0 < 2*A*x-x^2 := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left b h,f,mul_le_mul_of_nonneg_right a p.le,
      mul_le_mul_of_nonneg_left l y.le]
  intro a
  have v : 0 < 2*A*x-x^2 := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) a)
    (sq_nonneg _)
  refine ⟨by nlinarith,lt_of_mul_lt_mul_left ?_ h.le⟩
  nlinarith only [a,mul_le_mul_of_nonneg_left u v.le,sq_nonneg x]

def ellipse (A s : ℝ) (h : 0 < A) (q : 0 ≤ s) : Touch :=
  ⟨⟨(1+s)^2,A^2,A,1+s,A^2*(1+s)^2,by positivity,by positivity,by positivity⟩,
    by simp only [mul_comm],by rfl⟩

theorem plane_iff (A s x t : ℝ) (h : 0 < A) (q : 0 ≤ s) :
    touches (ellipse A s h q) (x,1+t) ↔ plane A s x t := by
  simp only [touches,ellipse,ContinuousAxisEllipse2.contains,plane]
  constructor <;> intro a <;> linarith

end
end EpsNets3D.Transversals.Omit
