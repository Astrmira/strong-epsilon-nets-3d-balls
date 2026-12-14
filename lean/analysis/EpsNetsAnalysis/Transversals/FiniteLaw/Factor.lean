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

theorem on_rows (P : Law Ω) (j : B) (f : (A → Ω) → ℝ) :
    (product fun _ : A × B => P).avg (fun x => f (fun i => x (i,j))) =
    (product fun _ : A => P).avg f := by
  rw [regroup]
  exact at_one _ j f

theorem on_cols (P : Law Ω) (i : A) (f : (B → Ω) → ℝ) :
    (product fun _ : A × B => P).avg (fun x => f (fun j => x (i,j))) =
    (product fun _ : B => P).avg f := by
  let e : (B × A → Ω) ≃ (A × B → Ω) :=
    ⟨fun x v => x (v.2,v.1),fun x v => x (v.2,v.1),fun _ => rfl,fun _ => rfl⟩
  apply Eq.trans _ (on_rows P i f)
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [product,Fintype.prod_prod_type,e,Equiv.coe_fn_mk]
  rw [prod_comm]

theorem exp_prod (P : Law Ω) (g : A → Ω → ℝ) (h : ∀ i,P.avg (fun x => Real.exp (g i x)) ≤ 1) :
    (product fun _ : A => P).avg (fun x => Real.exp (∑ i,g i (x i))) ≤ 1 := by
  simp_rw [Real.exp_sum]
  rw [product_avg (fun _ : A => P) (fun i x => Real.exp (g i x))]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (Real.exp_pos _).le)
    (fun i _ => h i)

theorem exp_pair (P : Law Ω) (Q : Law Ω') (g : A → Ω → ℝ) (f : (A → Ω) → B → Ω' → ℝ)
    (h : ∀ i,P.avg (fun x => Real.exp (g i x)) ≤ 1)
    (v : ∀ x j,Q.avg (fun y => Real.exp (f x j y)) ≤ 1) :
    ((product fun _ : A => P).both (product fun _ : B => Q)).avg
      (fun x => Real.exp ((∑ i,g i (x.1 i)) + ∑ j,f x.1 j (x.2 j))) ≤ 1 := by
  rw [Law.both_avg]
  apply le_trans _ (exp_prod P g h)
  apply Law.avg_le
  intro x
  simp only [Real.exp_add]
  rw [Law.avg_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (exp_prod _ _ (v x))

end
end EpsNets3D.Transversals.Prob
