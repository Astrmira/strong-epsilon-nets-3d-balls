module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Events
public import EpsNetsAnalysis.Transversals.SecondMoment

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset


variable {A B U V Ω Ω' I J : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
    [Fintype I] [Fintype J]

namespace Law

theorem as_sum (P : Law Ω) (f : Ω → Prop) [DecidablePred f] :
    P.pr f = ∑ x,if f x then P.mass x else 0 := by
  rw [pr_def]
  exact sum_congr rfl fun x _ => by by_cases h : f x <;> simp [h]

theorem truncate [Nonempty A] (P : Law Ω) (f : Ω → A → Prop) (g : Ω → Prop)
    (u : A → ℝ) {e : ℝ} (l : 0 < e) (s : (Fintype.card A:ℝ)^2*e ≤ 2)
    (q : ∀ i,0 ≤ u i) (v : ∀ i, 2*u i ≤ Fintype.card A*P.pr (fun x => f x i))
    (r : ∀ i j,i ≠ j → P.pr (fun x => f x i ∧ f x j) ≤ u i*u j)
    (h : ∀ x i,f x i → g x) :
    ∑ i,min (u i/e) 1 ≤ Fintype.card A*min (P.pr g/e) 1 := by
  simp only [pr_def] at v
  have k (i j : A) (e : i ≠ j) := (P.as_sum (fun x => f x i ∧ f x j)).symm.le.trans (r i j e)
  have z := (truncated_tail P.mass P.nonneg f u q l s v k).2
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply min_le_min _ le_rfl
  apply div_le_div_of_nonneg_right _ l.le
  have b : P.pr (fun x => ∃ i,f x i) ≤ P.pr g := by
    exact P.pr_mono fun x a => a.elim (h x)
  exact (P.as_sum (fun x => ∃ i,f x i)).symm.le.trans b

end Law

end
end EpsNets3D.Transversals.Prob
