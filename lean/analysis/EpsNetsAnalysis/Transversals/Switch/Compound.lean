module

public import EpsNetsAnalysis.Transversals.Switch.Join
public import EpsNetsAnalysis.Transversals.FiniteLaw.Factor

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] [DecidableEq B] {G : Stage A Ω} {F : Stage B Ω'}

namespace Stage

theorem ExpBound.join (g : G.ExpBound η t w) (f : F.ExpBound η r w) :
    (G.join F).ExpBound η (t+r) w := by
  intro c s
  have u := exp_pair G.law F.law
    (fun j x => η*((t:ℝ)*reward (row c j) w-G.payout (row c j) (row s j) x))
    (fun x i y => η*((r:ℝ)*reward (mid (G.chip ∘ x) c i) w-
        F.payout (mid (G.chip ∘ x) c i) (step (G.chip ∘ x) c s i) y))
    (fun _ => g _ _) (fun _ _ => f _ _)
  apply le_trans _ u
  apply Law.avg_le
  rintro ⟨x,y⟩
  exact le_of_eq (congrArg Real.exp (join_score G F c s x y w t r η))

theorem Charge.join {P : Law Bool} (g : G.Charge P a) (f : F.Charge P b) :
    (G.join F).Charge P (a+b) := by
  rintro ⟨x,y⟩
  let R := product (fun _ : A × B => P)
  have l (j) : R.avg (fun z => G.toll (x j) (row z j)) ≤ a * Fintype.card A := by
    unfold R row
    rw [on_rows P j (G.toll _)]
    exact g _
  have m (i) : R.avg (fun z => F.toll (y i) (through G x z i)) ≤ b * Fintype.card B := by
    have r := reindex P (first (G.chip ∘ x)).symm
      (fun z => F.toll (y i) (fun j => z (i,j)))
    exact r.le.trans ((on_cols P i (F.toll _)).le.trans (f _))
  change R.avg (fun z => (∑ j,G.toll (x j) (row z j)) +
    ∑ i,F.toll (y i) (through G x z i)) ≤ _
  simp only [Law.avg_add,Law.avg_sum]
  apply (add_le_add (sum_le_sum (s:=univ) fun j _ => l j)
    (sum_le_sum (s:=univ) fun i _ => m i)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

end Stage

end
end EpsNets3D.Transversals.Switch
