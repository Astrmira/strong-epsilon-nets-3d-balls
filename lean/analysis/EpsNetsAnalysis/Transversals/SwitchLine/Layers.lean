module

public import EpsNetsAnalysis.Transversals.SwitchLine.Iterate
public import EpsNetsAnalysis.Transversals.SwitchLine.Profit

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] {m l u j i d : ℕ} {θ α v : ℝ}

/-- 同一张恒等开关表同时支持所有满足窗口条件的输入律和任意入口分数。 -/
theorem identity_layers (m l : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (G : Chip A),
      Fintype.card A=m^l ∧ G.Bounded (l*m) ∧ progress G m l := by
  induction l with
  | zero =>
    exact ⟨Unit,inferInstance,inferInstance,idle _,by simp,by intro i j;simp [idle],progress_zero _ _⟩
  | succ l ih =>
    obtain ⟨A,inst,d,G,q,h,g⟩ := ih
    refine ⟨A × Fin m,inferInstance,inferInstance,extendChip G m,?_,?_,g.succ⟩
    · rw [Fintype.card_prod,q,Fintype.card_fin,pow_succ]
    rw [Nat.succ_mul]
    exact chain_cap _ _ (fun _ => h) (fun _ i j => by
      simpa using card_le_univ ((sweep m).hit i j))

end
end EpsNets3D.Transversals.Switch
