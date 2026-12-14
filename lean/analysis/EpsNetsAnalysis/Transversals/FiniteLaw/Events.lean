module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Tilt
public import EpsNetsAnalysis.Transversals.FiniteLaw.Independence

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

namespace Law

theorem pr_add (P : Law Ω) {f g h : Ω → Prop} (a : ∀ x,f x → h x) (b : ∀ x,g x → h x)
    (e : ∀ x,f x → ¬g x) : P.pr f+P.pr g ≤ P.pr h := by
  unfold pr
  rw [←avg_add]
  apply avg_le
  intro i
  by_cases k : f i
  · simp [k,a _ k,e _ k]
  by_cases l : g i
  · simp [k,l,b _ l]
  simp [k,l];split <;> simp

theorem pr_complement (P : Law Ω) (f g : Ω → Prop) (e : ∀ x,f x → g x) :
    P.pr (fun x => g x ∧ ¬f x) = P.pr g-P.pr f := by
  unfold pr
  rw [←avg_sub]
  congr 1
  ext i
  by_cases k : f i
  · simp [k,e _ k]
  simp [k]

end Law

theorem all_part (P : A → Law Ω) (S : Finset A) (f : A → Ω → Prop) :
    (product P).pr (fun x => ∀ i ∈ S,f i (x i)) =
      ∏ i ∈ S,(P i).pr (f i) := by
  unfold Law.pr
  rw [←product_part]
  congr 1
  ext x
  split
  next h => exact (prod_eq_one (fun i g => ite_eq_left (h i g))).symm
  next h =>
    push Not at h
    obtain ⟨i,v,r⟩ := h
    exact (prod_eq_zero v (ite_eq_right r)).symm

theorem two_events (P : A → Law Ω) {i j : A} (e : i ≠ j) (f g : Ω → Prop) :
    (product P).pr (fun x => f (x i) ∧ g (x j)) = (P i).pr f * (P j).pr g := by
  unfold Law.pr
  rw [←at_two P e]
  congr 1
  ext x
  by_cases h : f (x i) <;> simp [h]

end
end EpsNets3D.Transversals.Prob
