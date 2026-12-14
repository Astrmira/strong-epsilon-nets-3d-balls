module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Regroup

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

theorem at_two (P : A → Law Ω) {i j : A} (e : i ≠ j) (f g : Ω → ℝ) :
    (product P).avg (fun x => f (x i)*g (x j)) = (P i).avg f * (P j).avg g := by
  simpa [e,e.symm] using
    product_part P {i,j} (fun a u => if a=i then f u else g u)

theorem at_three (P : A → Law Ω) {i j k : A} (e : i ≠ j) (l : j ≠ k) (h : i ≠ k)
    (f g w : Ω → ℝ) :
    (product P).avg (fun x => f (x i)*(g (x j)*w (x k))) =
      (P i).avg f * ((P j).avg g * (P k).avg w) := by
  simpa [e,e.symm,l,l.symm,h,h.symm] using
    product_part P {i,j,k} (fun a u => if a=i then f u else if a=j then g u else w u)

def weightAt (P : Law Ω) (f : Ω → ℝ) (p : ∀ x,0 ≤ f x) (a : P.avg f=1) : Law Ω where
  mass x := P.mass x*f x
  nonneg _ := mul_nonneg (P.nonneg _) (p _)
  total := a

theorem weight_avg (P : Law Ω) (f : Ω → ℝ) (p : ∀ x,0 ≤ f x) (a : P.avg f=1)
    (g : Ω → ℝ) : (weightAt P f p a).avg g=P.avg (fun x => f x*g x) := by
  simp [weightAt,Law.avg,mul_assoc]

theorem weight_all (P : A → Law Ω) (f : A → Ω → ℝ) (p : ∀ i x,0 ≤ f i x)
    (a : ∀ i,(P i).avg (f i)=1) (g : (A → Ω) → ℝ) :
    (product fun i => weightAt (P i) (f i) (p i) (a i)).avg g =
      (product P).avg (fun x => (∏ i,f i (x i))*g x) := by
  simp [weightAt,Law.avg,product,prod_mul_distrib,mul_assoc]

theorem weight_part (P : A → Law Ω) (S : Finset A) (f : A → Ω → ℝ)
    (p : ∀ i x,0 ≤ f i x) (a : ∀ i,(P i).avg (f i)=1) :
    ∃ Q : A → Law Ω,(∀ i ∈ S,Q i=weightAt (P i) (f i) (p i) (a i)) ∧
      (∀ i ∉ S,Q i=P i) ∧ ∀ g : (A → Ω) → ℝ,
      (product Q).avg g=(product P).avg fun x => (∏ i ∈ S,f i (x i))*g x := by
  let Q := fun i => if i ∈ S then weightAt (P i) (f i) (p i) (a i) else P i
  refine ⟨Q,fun i u => ite_eq_left u,fun i u => ite_eq_right u,fun g => ?_⟩
  apply sum_congr rfl
  intro x _
  have k : ∏ i,(Q i).mass (x i) =
      (∏ i,(P i).mass (x i))*(∏ i ∈ S,f i (x i)) := by
    have u : (∏ i,if i ∈ S then f i (x i) else 1) = ∏ i ∈ S,f i (x i) := by
      simp only [prod_ite_mem,univ_inter]
    rw [←u,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases e : i ∈ S <;> simp [Q,e,weightAt]
  simp only [product,k,mul_assoc]

end
end EpsNets3D.Transversals.Prob
