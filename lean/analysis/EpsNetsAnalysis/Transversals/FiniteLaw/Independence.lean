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

def replaceOne (i : A) : ((A → Ω) × Ω) ≃ ((A → Ω) × Ω) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by intro; simp
  right_inv := by intro; simp

theorem single_product (P : A → Law Ω) (i : A) (f : Ω → ℝ) (g : (A → Ω) → ℝ)
    (h : ∀ x y : A → Ω,(∀ j,j ≠ i → x j=y j) → g x=g y) :
    (product P).avg (fun x => f (x i)*g x) = (P i).avg f*(product P).avg g := by
  rw [←Law.avg_fst (product P) (P i),←Law.avg_right]
  have u : ((product P).both (P i)).avg (fun x => f x.2*g x.1) =
      (P i).avg fun v => f v*(product P).avg g := by
    rw [Law.both_avg,Law.avg_swap]
    simp only [Law.avg_mul]
  rw [←u]
  apply Fintype.sum_equiv (replaceOne i)
  rintro ⟨x,v⟩
  have d := h x (Function.update x i v) (by
    intro j e;rw [Function.update_of_ne e])
  have a : (∏ j,(P j).mass (x j))*(P i).mass v =
      (∏ j,(P j).mass (Function.update x i v j))*(P i).mass (x i) := by
    rw [←mul_prod_erase _ _ (mem_univ i),
      ←mul_prod_erase _ (fun j => (P j).mass (Function.update x i v j)) (mem_univ i),
      Function.update_self]
    have b : (∏ j ∈ univ.erase i,(P j).mass (Function.update x i v j)) =
        ∏ j ∈ univ.erase i,(P j).mass (x j) :=
      prod_congr rfl fun j e => by rw [Function.update_of_ne (mem_erase.mp e).1]
    rw [b];ring
  simp only [Law.both,product,replaceOne,Equiv.coe_fn_mk,d,a]

theorem independent_event (P : A → Law Ω) (i : A) (f : Ω → Prop) (g : (A → Ω) → Prop)
    (h : ∀ x y : A → Ω,(∀ j,j ≠ i → x j=y j) → (g x ↔ g y)) :
    (product P).pr (fun x => f (x i) ∧ g x) = (P i).pr f*(product P).pr g := by
  unfold Law.pr
  rw [←single_product P i _ _ (by intro x y e;rw [h x y e])]
  apply congrArg (product P).avg
  ext x
  by_cases a : f (x i) <;> simp [a]

end
end EpsNets3D.Transversals.Prob
