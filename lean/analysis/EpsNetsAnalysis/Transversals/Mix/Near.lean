module

public import EpsNetsAnalysis.Transversals.Mix.Common

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

/-- 在保留率的因子二邻域内，允许同一截断高度及报酬。 -/
def Band (m : ℕ) (ρ ε : ℝ) (w : Mark → ℝ) :=
  ∀ θ : ℝ,ρ/2 ≤ θ → θ ≤ 2*ρ → θ ≤ 1 → Ready m θ ε w

/-- 这里的误差是每个地址每步的绝对误差。 -/
structure Tolerance (n : ℕ) (ρ C γ δ : ℝ) : Prop where
  pos : 0 < γ
  rate : 3*γ ≤ ρ/4
  small : (n:ℝ)*(3*γ)*C ≤ δ

theorem tolerance_exists (n : ℕ) (a : 0 < ρ) (v : 0 < C) (d : 0 < δ) :
    ∃ γ : ℝ,Tolerance n ρ C γ δ := by
  let γ := min (ρ/12) (δ/((n+1:ℝ)*3*C))
  have g : 0 < γ := by unfold γ;positivity
  refine ⟨γ,g,by linarith only [show γ ≤ ρ/12 from min_le_left ..],?_⟩
  have u := (le_div_iff₀ (by positivity : (0:ℝ) < (n+1:ℝ)*3*C)).mp
    (show γ ≤ δ/((n+1:ℝ)*3*C) from min_le_right ..)
  linarith only [u,mul_pos g v]

namespace Draw

variable (X : Draw A Ω) [Nonempty A]

def typical (ρ : ℝ) := |X.population - (Fintype.card A:ℝ)*ρ| ≤ Fintype.card A*(ρ/4)

theorem typical_sub {Y : Draw A Ω} (x : X.typical ρ) (u : Y.uniform θ p)
    (b : |X.population-Y.population| ≤ Fintype.card A*(ρ/4)) :
    ρ/2 ≤ θ ∧ θ ≤ 2*ρ := by
  unfold typical at x
  rw [Y.population_uniform u] at b
  have n : (0:ℝ) < Fintype.card A := by positivity
  obtain ⟨x1,x2⟩ := abs_le.mp x
  obtain ⟨b1,b2⟩ := abs_le.mp b
  constructor <;> apply le_of_mul_le_mul_left _ n <;> linarith only [x1,x2,b1,b2]

theorem near_income {G : Chip A} {Z : Law Mark} (prog : progress G m l)
    (r : Band m ρ ε w) (b : ∀ j,w j ≤ C) (c : 0 < C)
    (v : ρ ≤ 1) (q : Tolerance (Fintype.card A) ρ C γ δ)
    (u : delay m ε ≤ l) (x : X.typical ρ) (e : X.Near Z γ) :
    (l-delay m ε)*(X.promise w - Fintype.card A*δ) ≤ X.income G := by
  have h := q.rate
  obtain ⟨t,Q,y,hi,f⟩ := X.common q.pos.le (by linarith) e
  have t0 : 0 < t := by linarith
  obtain ⟨Y,i,k,j,pair,pop⟩ := X.subdraw t0 hi f
  obtain ⟨θ,p,_,o,p0,p1,s⟩ := Y.parameterize i
  obtain ⟨low,high⟩ := X.typical_sub x s
    (pop.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  have z := prog.homogeneous (r θ low high o) s p0 p1 u
  have d : (l-delay m ε)*Y.promise w ≤ Y.income G := by
    rw [Y.promise_uniform s]
    exact le_trans (le_of_eq (by ring)) z
  have t1 := X.transfer G Y k j (pow_nonneg t0.le _) pair b (sub_nonneg.mpr u) d
  have t2 : 1-t^Fintype.card A ≤ (Fintype.card A:ℝ)*(3*γ) := by
    have p' := one_add_mul_le_pow (show (-2:ℝ) ≤ t-1 by linarith) (Fintype.card A)
    rw [show 1+(t-1)=t by ring] at p'
    linarith only [p',mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]
  have t3 := (mul_le_mul_of_nonneg_right t2 c.le).trans q.small
  linarith only [t1,mul_le_mul_of_nonneg_left t3
    (mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)))]

end Draw

end
end EpsNets3D.Transversals.Switch
