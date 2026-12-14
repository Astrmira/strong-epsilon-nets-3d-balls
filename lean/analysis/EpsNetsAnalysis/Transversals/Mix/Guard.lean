module

public import EpsNetsAnalysis.Transversals.Mix.Block

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

/-- 启动、非均匀输入和随机移位的三份误差。 -/
theorem block_loss {u n x y : ℝ} (n0 : 0 ≤ n) (d : 0 < δ)
    (u0 : 0 ≤ u) (h : 0 ≤ θ ∧ θ ≤ 1)
    (a : u*C ≤ δ*l) (b : θ*C ≤ δ) (z : x ≤ n*C)
    (r : (l-u)*(x-n*δ) ≤ y) (q : 0 ≤ y) :
    (l:ℝ)*(x-n*(3*δ)) ≤ (1-θ)*y := by
  by_cases v : 0 ≤ x-n*δ
  · have t := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h.2)
    have k := mul_le_mul_of_nonneg_left z u0
    have e := mul_le_mul_of_nonneg_left z (show 0 ≤ θ*l from mul_nonneg h.1 (Nat.cast_nonneg _))
    have f := mul_nonneg (mul_nonneg h.1 u0) v
    linarith only [t,k,e,f,mul_le_mul_of_nonneg_left a n0,
      mul_le_mul_of_nonneg_left b (mul_nonneg n0 (Nat.cast_nonneg (α:=ℝ) l)),
      mul_nonneg (mul_nonneg u0 n0) d.le,
      mul_nonneg (mul_nonneg (mul_nonneg h.1 (Nat.cast_nonneg (α:=ℝ) l)) n0) d.le]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (by linarith only [v,mul_nonneg n0 d.le])) (mul_nonneg (sub_nonneg.mpr h.2) q)

namespace Kit

variable (K : Kit A) [Nonempty A]

def factor (A : Type) [Fintype A] (l : ℕ) (C θ γ : ℝ) :=
  (l:ℝ)*(Fintype.card A*C)/(θ*(Fintype.card A:ℝ)⁻¹*γ^2)

theorem guard (h : 0 ≤ θ ∧ θ ≤ 1) (t : 0 < θ) (c : 0 < C) (d : 0 < δ)
    (a : 0 < ρ) (v : ρ ≤ 1) (e : 0 < ε)
    (p : progress K.plain m l) (r : Band m ρ ε w) (b : ∀ j,w j ≤ C)
    (u : delay m ε ≤ l) (s : delay m ε*C ≤ δ*l)
    (f : θ*C ≤ δ) (q : Tolerance (Fintype.card A) ρ C γ δ) :
    (K.block h c ρ l).Guard (factor A l C θ γ) l (debit w (3*δ)) := by
  intro Ψ _ X
  rw [X.debit_eq]
  let G := K.block h c ρ l
  have low : (l:ℝ)*(X.promise w-Fintype.card A*(3*δ)) ≤ l*(Fintype.card A*C) :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (X.promise_le b))
      (Nat.cast_nonneg _)
  have wide := q.pos
  have y : 0 ≤ factor A l C θ γ := by unfold factor;positivity
  have paid := K.pays h c ρ l X
  by_cases z : X.typical ρ
  · rcases G.near_or_drop X (K.reaches h c ρ l) (by positivity) wide with ⟨Z,i⟩|i
    · have n := X.near_income p r b c v q u z i
      have k := block_loss (Nat.cast_nonneg _) d
        (show 0 ≤ delay m ε by unfold delay;positivity) h s f (X.promise_le b) n
        (X.income_nonneg _)
      exact k.trans ((le_add_of_nonneg_right (X.expense_pos c ρ l)).trans
        (paid.trans (le_add_of_nonneg_right (mul_nonneg y (G.drop_nonneg X)))))
    have key : (l:ℝ)*(Fintype.card A*C) ≤ factor A l C θ γ*G.dropEnergy X := by
      unfold factor
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left i (by positivity)
    exact low.trans (key.trans (le_add_of_nonneg_left (G.revenue_pos X)))
  have amt := X.atypical a c z l
  exact (low.trans amt).trans ((le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr h.2) (X.income_nonneg K.plain))).trans
    (paid.trans (le_add_of_nonneg_right (mul_nonneg y (G.drop_nonneg X)))))

end Kit

end
end EpsNets3D.Transversals.Switch
