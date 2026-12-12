module

public import EpsNetsAnalysis.BinaryBalls
public import EpsNetsAnalysis.BinaryVC

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

variable {α ρ : Type} {ranges : ρ → α → Prop} {d : ℕ} {p : Label → α}

def finiteContains (T : Finset (Finset α)) (S : {S // S ∈ T}) (x : α) : Prop := x ∈ S.val

def Hard (ranges : ρ → α → Prop) (ε : ℝ) (P : Finset α) : Prop :=
  P.Nonempty ∧ ∀ N, StrongNet ranges ε P N → logBound ε ≤ N.card

theorem Hard.standard {ε : ℝ} {P : Finset α} (h : Hard ranges ε P) :
    ∀ N, StrongNetAtLeast ranges ε P N → logBound ε ≤ N.card :=
  fun N hN => h.2 N hN.toStrict

/-- 困难性在选定的有限测试上就成立，所有测试又确实来自指定的连续族。 -/
def FiniteWitness (ranges : ρ → α → Prop) (ε : ℝ) (P : Finset α) : Prop :=
  ∃ T : Finset (Finset α), T.vcDim = 2 ∧ (∀ S ∈ T, ∃ A, S = P.filter (ranges A)) ∧
    Hard (finiteContains T) ε P

theorem Represents.witness (rep : Represents ranges d p) (hd : 1 ≤ d)
    {ε : ℝ} (he : 0 < ε)
    (hb : logBound ε ≤ ((labels d).card : ℝ) * (1 - ε * (2:ℝ)^(d-1))) :
    FiniteWitness ranges ε ((labels d).image p) := by
  have h : Represents (finiteContains (tests d p)) d p := by
    intro q hq
    exact ⟨⟨_,mem_image.mpr ⟨q,hq,rfl⟩⟩,fun _ hr => rep.trace_iff q hr⟩
  exact ⟨_,rep.vc_two hd,rep.real_traces,h.lower hd he hb⟩

def tangentContains (q : ℝ × {b : ℝ // 1 ≤ b}) (x : ℝ × ℝ) : Prop :=
  (tangentEllipse q.1 q.2.val (zero_lt_one.trans_le q.2.property)).contains x

theorem tangent_rep (d : ℕ) : Represents tangentContains d (ellipsePoint d) :=
  fun q hq => ⟨(A d q.1,⟨V d q.2,V_one _ _⟩),fun _ hr => ellipse_iff hr hq⟩

private theorem image_all (f : Label → α) (Q : α → Prop) (h : ∀ r, Q (f r)) :
    ∀ x ∈ (labels d).image f, Q x := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  exact h r

/-- 同一个阈值、同一个深度、同一张二进表。每一结论包括真实几何范围和强网的选点限制。 -/
theorem primal_logarithmic {ε δ : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) (hδ : 0 < δ) :
    (∃ P : Finset (ℝ × ℝ), (∀ x ∈ P, 3/4 < x.1 ∧ x.1 < 2 ∧ 0 < x.2) ∧
      Hard Triangle.contains ε P ∧ Hard Triangle.trimmed ε P ∧
      FiniteWitness Triangle.contains ε P ∧ FiniteWitness Triangle.trimmed ε P) ∧
    (∃ P : Finset (ℝ × ℝ), Hard ContinuousAxisEllipse2.contains ε P ∧
      Hard tangentContains ε P ∧ FiniteWitness tangentContains ε P) ∧
    (∃ P : Finset (ℝ × ℝ × ℝ), (∀ x ∈ P, cylinder x) ∧
      Hard ContinuousBall3.contains ε P ∧ Hard (restrictedContains δ) ε P ∧
      FiniteWitness (restrictedContains δ) ε P) := by
  obtain ⟨d,hd,_,_,hb⟩ := choose_depth he hu
  obtain ⟨t,l,rep,full⟩ := ball_rep d hδ
  refine ⟨⟨_,?_,(triangle_rep d).lower hd he hb,(trimmed_rep d).lower hd he hb,
      (triangle_rep d).witness hd he hb,(trimmed_rep d).witness hd he hb⟩,
    ⟨_,(ellipse_rep d).lower hd he hb,(tangent_rep d).lower hd he hb,(tangent_rep d).witness hd he hb⟩,
    ⟨_,?_,full.lower hd he hb,rep.lower hd he hb,rep.witness hd he hb⟩⟩
  · apply image_all
    intro r
    exact ⟨(X_range d r).1,(X_range d r).2,Y_pos d r⟩
  · apply image_all
    exact on_cylinder _ _ _

end
end EpsNets3D.BinaryGrid
