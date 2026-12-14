module

public import EpsNetsAnalysis.Transversals.Switch.Finish
public import EpsNetsAnalysis.Transversals.Switch.Compound
public import EpsNetsAnalysis.Transversals.FiniteLaw.Union

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] [Nonempty A] {J : Type} [Fintype J] [Nonempty J]

def totalGood (G : Chip A) (c : A → Mark) := ∑ i, if c i=green then (G.best c i:ℝ) else 0

theorem Stage.forall_marks (G : Stage A Ω) (w : J → Mark → ℝ)
    (u : ∀ j,G.ExpBound η t (w j)) (l : 0 < η) (v : ∀ x,(G.chip x).Bounded k)
    (b : (Fintype.card J:ℝ) * (3*(k+1:ℕ):ℕ) ≤ Real.exp (η*ε)) :
    ∃ x,∀ j c, (t:ℝ)*reward c (w j) ≤
      totalGood (G.chip x) c + G.toll x (holds c)+ε*Fintype.card A := by
  let Z (j : J) (y : A → Mark × Fin (k+1)) (x : Ω) :=
    η*((t:ℝ)*reward (fun i => (y i).1) (w j) -
      G.payout (fun i => (y i).1) (fun i => (y i).2.val) x)
  have q : Fintype.card Mark=3 := by decide +kernel
  obtain ⟨x,h⟩ := G.law.tests Z (t:=η*ε) (fun j y => u j _ _) (by
    rw [Fintype.card_prod,Fintype.card_fin,q];exact b)
  refine ⟨x,fun j c => ?_⟩
  have e := h j (fun i => (c i,(G.chip x).initial c (v x) i))
  dsimp only [Z] at e
  rw [mul_assoc η ε] at e
  have d := le_of_mul_le_mul_left e l
  simp only [payout] at d
  unfold totalGood
  linarith only [d,(G.chip x).finish c (v x)]

end
end EpsNets3D.Transversals.Switch
