module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Joint

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

theorem regroup (P : A × B → Law Ω) (f : (A × B → Ω) → ℝ) :
    (product P).avg f =
      (product fun b => product fun a => P (a,b)).avg
        (fun x => f (fun v => x v.2 v.1)) := by
  let e : (A × B → Ω) ≃ (B → A → Ω) :=
    ⟨fun x b a => x (a,b), fun x v => x v.2 v.1,fun _ => rfl,fun _ => rfl⟩
  unfold Law.avg
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [product,Fintype.prod_prod_type,e,Equiv.coe_fn_mk]
  rw [prod_comm]

theorem paired (P : A → Law Ω) (Q : A → Law Ω') (f : (A → Ω × Ω') → ℝ) :
    (product fun a => (P a).both (Q a)).avg f =
      (product P).avg fun x => (product Q).avg fun y => f (fun i => (x i,y i)) := by
  let e : (A → Ω × Ω') ≃ ((A → Ω) × (A → Ω')) :=
    ⟨fun x => (fun i => (x i).1,fun i => (x i).2),fun u i => (u.1 i,u.2 i),
      fun _ => rfl, fun _ => rfl⟩
  rw [← Law.both_avg (product P) (product Q) (fun u => f (fun i => (u.1 i,u.2 i)))]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [product,Law.both,e,Equiv.coe_fn_mk,prod_mul_distrib]

theorem at_one (P : A → Law Ω) (i : A) (f : Ω → ℝ) :
    (product P).avg (fun x => f (x i)) = (P i).avg f := by
  simpa using product_part P {i} (fun _ => f)

theorem reindex (P : Law Ω) (e : A ≃ A) (f : (A → Ω) → ℝ) :
    (product (fun _ : A => P)).avg (fun x => f (x ∘ e)) =
      (product fun _ : A => P).avg f := by
  let g : (A → Ω) ≃ (A → Ω) :=
    ⟨fun x => x ∘ e,fun x => x ∘ e.symm,by intro;ext;simp,by intro;ext;simp⟩
  refine Fintype.sum_equiv g _ _ fun x => ?_
  simp only [product,g,Equiv.coe_fn_mk,Function.comp_apply]
  rw [Equiv.prod_comp e (fun i => P.mass (x i))]

end
end EpsNets3D.Transversals.Prob
