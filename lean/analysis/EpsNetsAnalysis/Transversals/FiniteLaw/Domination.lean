module

public import EpsNetsAnalysis.Transversals.FiniteLaw.Tilt

@[expose] public section

namespace EpsNets3D.Transversals.Prob
noncomputable section
open scoped Classical
open Finset

namespace Law

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {r : ℝ}

/-- 有限概率律沿状态函数的像。 -/
def imageLaw (P : Law Ω) (c : Ω → B) : Law B where
  mass b := P.pr fun x => c x=b
  nonneg _ := P.pr_pos _
  total := by
    simp_rw [pr_def]
    rw [sum_comm]
    simp [P.total]

theorem image_avg (P : Law Ω) (c : Ω → B) (f : B → ℝ) :
    (P.imageLaw c).avg f = P.avg (fun x => f (c x)) := by
  simp only [avg,imageLaw,pr_def,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem mass_le_one (P : Law Ω) (x : Ω) : P.mass x ≤ 1 :=
  (single_le_sum (fun i _ => P.nonneg i) (mem_univ x)).trans_eq P.total

/-- r 倍的 Q 逐点由 P 支配。 -/
def Contains (P Q : Law Ω) (r : ℝ) := ∀ x,r*Q.mass x ≤ P.mass x

variable {P Q : Law Ω}

theorem Contains.nonnegative (h : P.Contains Q r) {f : Ω → ℝ} (u : ∀ x,0 ≤ f x) :
    r*Q.avg f ≤ P.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (h i) (u i)

/-- 只需给比较函数一个上界，无需给实际收益设截断。 -/
theorem Contains.bounded (h : P.Contains Q r) {f : Ω → ℝ} {b : ℝ} (u : ∀ x,f x ≤ b) :
    P.avg f ≤ r*Q.avg f + (1-r)*b := by
  have e := h.nonnegative (f:=fun x => b-f x) (fun x => sub_nonneg.mpr (u x))
  rw [avg_sub,avg_sub,avg_const,avg_const] at e
  linarith

theorem Contains.upper (h : P.Contains Q r) (x : Ω) :
    P.mass x ≤ r*Q.mass x + (1-r) := by
  have e := h.bounded (b:=1) (f:=fun y => if y=x then 1 else 0)
    (by intro y;split <;> norm_num)
  simpa [avg] using e

theorem Contains.product [DecidableEq A] {P Q : A → Law Ω} (g : 0 ≤ r)
    (h : ∀ i,(P i).Contains (Q i) r) :
    (Prob.product P).Contains (Prob.product Q) (r^Fintype.card A) := by
  intro x
  change r^Fintype.card A * (∏ i,(Q i).mass (x i)) ≤ ∏ i,(P i).mass (x i)
  rw [←card_univ,←prod_const,←prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg g ((Q i).nonneg (x i))) (fun i _ => h i (x i))

/-- 把较小的颜色质量提升回原样本空间，保持每种颜色的条件分数律。
从未出现的颜色由支配条件推出质量为零。 -/
theorem lift_image (P : Law Ω) (c : Ω → B) (Q : Law B) (g : 0 < r)
    (h : (P.imageLaw c).Contains Q r) :
    ∃ R : Law Ω, P.Contains R r ∧ R.imageLaw c = Q := by
  let F := P.imageLaw c
  let f := fun b => Q.mass b/F.mass b
  have balance (b : B) : F.mass b*f b=Q.mass b := by
    by_cases v : F.mass b=0
    · have u : Q.mass b=0 := le_antisymm (le_of_mul_le_mul_left
        (by rw [mul_zero];exact (h b).trans_eq v) g) (Q.nonneg _)
      rw [v,u,zero_mul]
    exact mul_div_cancel₀ _ v
  have normal : P.avg (fun x => f (c x))=1 := by
    rw [←image_avg]
    exact (sum_congr rfl (fun b _ => balance b)).trans Q.total
  let R := weightAt P (fun x => f (c x))
    (fun x => div_nonneg (Q.nonneg _) (F.nonneg _)) normal
  refine ⟨R,?_,?_⟩
  · intro x
    have s : r*f (c x) ≤ 1 := by
      unfold f
      by_cases v : F.mass (c x)=0
      · simp [v]
      rw [←mul_div_assoc, div_le_iff₀ (lt_of_le_of_ne (F.nonneg _) (Ne.symm v)),one_mul]
      exact h _
    change r*(P.mass x*f (c x)) ≤ _
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (P.nonneg _) s
  suffices u : ∀ b,(R.imageLaw c).mass b=Q.mass b by
    have e := funext u
    cases Q
    generalize R.imageLaw c = T at e ⊢
    cases T
    simp only [mk.injEq] at *
    exact e
  intro b
  apply Eq.trans _ (balance b)
  change R.pr (fun x => c x=b)=P.pr (fun x => c x=b)*f b
  rw [pr_def,pr_def,sum_mul]
  exact sum_congr rfl fun x _ => by
    by_cases u : c x=b <;> simp [R,weightAt,u]

end Law

end
end EpsNets3D.Transversals.Prob
