module

public import EpsNetsAnalysis.Transversals.Mix.Palette

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Draw

variable (X : Draw A Ω)

/-- 颜色分布的共同下界。不要求三个颜色各有正质量。 -/
def Near (Z : Law Mark) (γ : ℝ) := ∀ i j,Z.mass j-γ ≤ (X.palette i).mass j

omit [DecidableEq A] [Fintype A] in
theorem common {Z : Law Mark} (g : 0 ≤ γ) (b : 3*γ < 1) (a : X.Near Z γ) :
    ∃ (r : ℝ) (Q : Law Mark), 1-3*γ ≤ r ∧ r ≤ 1 ∧
      ∀ i,(X.palette i).Contains Q r := by
  let q := fun j => max (Z.mass j-γ) 0
  let r := ∑ j,q j
  have l : 1-3*γ ≤ r := by
    have t := sum_le_sum (s:=univ) (fun j _ => show Z.mass j-γ ≤ q j from le_max_left ..)
    rw [sum_sub_distrib,Z.total,sum_const,card_univ,
      show Fintype.card Mark=3 by decide +kernel,nsmul_eq_mul,Nat.cast_ofNat] at t
    exact t
  have n : 0 < r := lt_of_lt_of_le (by linarith) l
  let Q : Law Mark :=
    ⟨fun j => q j/r,fun j => div_nonneg (le_max_right ..) n.le,
      by simp only [div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ n.ne'⟩
  refine ⟨r,Q,l,?_,?_⟩
  · exact (sum_le_sum (s:=univ) (fun j _ =>
      max_le (sub_le_self (Z.mass j) g) (Z.nonneg _))).trans_eq Z.total
  intro i j
  change r*(q j/r) ≤ _
  rw [mul_div_cancel₀ _ n.ne']
  exact max_le (a i j) ((X.palette i).nonneg j)

theorem subdraw {r : ℝ} {Q : Law Mark} (u : 0 < r) (v : r ≤ 1)
    (h : ∀ i,(X.palette i).Contains Q r) :
    ∃ Y : Draw A Ω,(∀ i,Y.palette i=Q) ∧ Y.inks=X.inks ∧ Y.scores=X.scores ∧
      X.joint.Contains Y.joint (r^Fintype.card A) ∧
      |X.population - Y.population| ≤ (Fintype.card A:ℝ)*(1-r) := by
  choose dist a e using fun i => Law.lift_image (X.dist i) (X.color i) Q u (h i)
  let Y : Draw A Ω := ⟨dist,X.color,X.points⟩
  refine ⟨Y,e,rfl,rfl,Law.Contains.product u.le a,?_⟩
  have bound (i : A) :
      |(Y.palette i).mass blank - (X.palette i).mass blank| ≤ 1-r := by
    rw [show Y.palette i=Q from e i,abs_le]
    have t := (h i).upper blank
    have c := h i blank
    constructor
    · linarith only [t,mul_le_of_le_one_left (Q.nonneg blank) v]
    linarith only [c,mul_le_of_le_one_right (sub_nonneg.mpr v) (Q.mass_le_one blank)]
  rw [population_eq,population_eq,sub_sub_sub_cancel_left,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => bound i)

omit [DecidableEq A] [Fintype A] in
theorem parameterize {Q : Law Mark} (h : ∀ i,X.palette i=Q) :
    ∃ θ p : ℝ,0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ X.uniform θ p := by
  let θ := 1-Q.mass blank
  have n := Q.nonneg green
  have t : Q.mass green ≤ θ := by
    unfold θ
    linarith [Q.nonneg red,total_marks Q]
  have k : θ ≤ 1 := sub_le_self _ (Q.nonneg _)
  refine ⟨θ,Q.mass green/θ,n.trans t,k,div_nonneg n (n.trans t),?_,
    X.fixed_color h ?_ (by unfold θ;ring)⟩
  · rcases (n.trans t).eq_or_lt with r|r
    · simp [←r]
    exact (div_le_one r).mpr t
  rcases (n.trans t).eq_or_lt with r|r
  · simp [←r,le_antisymm (t.trans_eq r.symm) n]
  exact (mul_div_cancel₀ _ r.ne').symm

/-- 乘积律中只保留各坐标共同的部分。比较仅用实际收益非负，
允许各颜色对应的条件分数完全不同且无统一上界。 -/
theorem transfer (G : Chip A) (Y : Draw A Ω)
    (e : Y.inks=X.inks) (f : Y.scores=X.scores)
    {a : ℝ} (u : 0 ≤ a) (h : X.joint.Contains Y.joint a)
    (b : ∀ j,w j ≤ C) (t : 0 ≤ T) (r : T*Y.promise w ≤ Y.income G) :
    T*X.promise w ≤ X.income G + T*((1-a)*(Fintype.card A*C)) := by
  have lower := h.nonnegative (f:=fun x => G.earned (Y.inks x) (Y.scores x))
    (fun x => Chip.earned_pos ..)
  have upper := h.bounded (f:=fun x => reward (Y.inks x) w) (b:=Fintype.card A*C)
    (by intro x;simpa [reward] using sum_le_sum (s:=univ) (fun i _ => b (Y.inks x i)))
  have z : a*Y.income G ≤ X.income G := by
    unfold income;simpa only [e,f] using lower
  have y : X.promise w ≤ a*Y.promise w+(1-a)*(Fintype.card A*C) := by
    unfold promise;simpa only [e] using upper
  linarith only [mul_le_mul_of_nonneg_left r u,mul_le_mul_of_nonneg_left y t,z]

end Draw

end
end EpsNets3D.Transversals.Switch
