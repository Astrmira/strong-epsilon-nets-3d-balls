module

public import EpsNetsAnalysis.Transversals.Mix.Energy
public import EpsNetsAnalysis.Transversals.Mix.Toll

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Stage

variable (G : Stage A Ω) (X : Draw A Ψ)

def revenue := G.law.avg (fun x => X.joint.avg (fun z =>
  G.payout (X.inks z) (X.scores z) x))

theorem revenue_pos : 0 ≤ G.revenue X :=
  sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..)
    (sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (G.nonneg ..))

/-- 色彩平方和的下降只按块首尾之差计入误差。 -/
def Guard (D : ℝ) (t : ℕ) (w : Mark → ℝ) :=
  ∀ {Ψ : Type} [Fintype Ψ] (X : Draw A Ψ),
    (t:ℝ)*X.promise w ≤ G.revenue X + D*G.dropEnergy X

end Stage

def debit (w : Mark → ℝ) (δ : ℝ) := fun i => w i-δ

theorem Draw.debit_eq (X : Draw A Ω) (w : Mark → ℝ) (δ : ℝ) :
    X.promise (debit w δ)=X.promise w-(Fintype.card A:ℝ)*δ := by
  simp only [Draw.promise,reward,debit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    Law.avg_sub,Law.avg_const]

/-- 恒等块和随机移位块共用同一地址集。后者只需每条路径都能进一个指定出口。 -/
structure Kit (A : Type) where
  plain : Chip A
  roll : A → Chip A
  star : A
  sends : ∀ i,(roll i).move i=star

namespace Kit

variable (K : Kit A) [Nonempty A] (h : 0 ≤ θ ∧ θ ≤ 1) (c : 0 < C)

def block (h : 0 ≤ θ ∧ θ ≤ 1) (c : 0 < C) (ρ : ℝ) (l : ℕ) : Stage A (Bool × A) where
  law := (bern θ h).both (Law.uniform A)
  chip x := if x.1 then K.roll x.2 else K.plain
  toll _ := penalty ρ C l
  positive _ := penalty_pos c ρ l

omit [DecidableEq A] in
theorem reaches (ρ : ℝ) (l : ℕ) :
    (K.block h c ρ l).Star (θ*(Fintype.card A:ℝ)⁻¹) := by
  refine ⟨K.star,fun i => ⟨(true,i),?_,?_⟩⟩
  · exact le_rfl
  exact K.sends i

theorem charges (a : 0 < ρ) (r : ρ ≤ 1) (b : 16*C ≤ δ*Fintype.card A*ρ) (l : ℕ) :
    (K.block h c ρ l).Charge (bern ρ ⟨a.le,r⟩) (δ*l) :=
  fun _ => penalty_charge _ a c b l

theorem pays (ρ : ℝ) (l : ℕ) (X : Draw A Ψ) :
    (1-θ)*X.income K.plain + X.expense ρ C l ≤ (K.block h c ρ l).revenue X := by
  let F := K.block h c ρ l
  have t : F.revenue X =
      F.law.avg (fun x => X.income (F.chip x)) + X.expense ρ C l := by
    simp only [Stage.revenue,Stage.payout,F,block,Law.avg_add,Law.avg_const,Draw.income,Draw.expense]
  rw [t]
  apply add_le_add_left
  change (1-θ)*X.income K.plain ≤ ((bern θ h).both (Law.uniform A)).avg
    (fun x => X.income (if x.1 then K.roll x.2 else K.plain))
  rw [Law.both_avg,bern_avg]
  simp only [Bool.false_eq_true,↓reduceIte,Law.avg_const]
  exact le_add_of_nonneg_left (mul_nonneg h.1
    (sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (X.income_nonneg _)))

end Kit

end
end EpsNets3D.Transversals.Switch
