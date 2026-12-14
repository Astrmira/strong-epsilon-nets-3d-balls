module

public import EpsNetsAnalysis.Transversals.Switch.Funds
public import EpsNetsAnalysis.Transversals.FiniteLaw.Exponential
public import EpsNetsAnalysis.Transversals.FiniteLaw.Regroup

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

def holds (c : A → Mark) (i : A) := decide (c i ≠ blank)

def reward (c : A → Mark) (w : Mark → ℝ) := ∑ i,w (c i)

/-- 附加项只读保留集，因此可在整张表固定之后一次控制。 -/
structure Stage (A Ω : Type) [Fintype Ω] where
  law : Law Ω
  chip : Ω → Chip A
  toll : Ω → (A → Bool) → ℝ
  positive : ∀ x z,0 ≤ toll x z

namespace Stage

variable (G : Stage A Ω)

def payout (c : A → Mark) (s : A → ℕ) (x : Ω) :=
  (G.chip x).earned c s + G.toll x (holds c)

def Expected (t : ℕ) (w : Mark → ℝ) :=
  ∀ c s,(t:ℝ)*reward c w ≤ G.law.avg (G.payout c s)

def ExpBound (η : ℝ) (t : ℕ) (w : Mark → ℝ) :=
  ∀ c s,G.law.avg (fun x => Real.exp (η*((t:ℝ)*reward c w-G.payout c s x))) ≤ 1

def Charge [DecidableEq A] (P : Law Bool) (a : ℝ) :=
  ∀ x,(product (fun _ : A => P)).avg (G.toll x) ≤ a * Fintype.card A

theorem nonneg (c : A → Mark) (s : A → ℕ) (x : Ω) : 0 ≤ G.payout c s x :=
  add_nonneg (Chip.earned_pos ..) (G.positive ..)

theorem exponential [Nonempty A] (t : ℕ) (ht : 0 < t) (e : 0 < ε) (b : ℝ) :
    ∃ η : ℝ,0 < η ∧ ∀ w : Mark → ℝ,(∀ i,w i ≤ b) → G.Expected t w →
      G.ExpBound η t (fun i => w i-ε) := by
  obtain ⟨u,l,f⟩ := G.law.exponential (t*(Fintype.card A:ℝ)*b)
    (show 0 < t*(Fintype.card A:ℝ)*ε by positivity)
  refine ⟨u,l,fun w y h c s => ?_⟩
  have q : (t:ℝ)*reward c w ≤ t*(Fintype.card A:ℝ)*b := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [reward] using (sum_le_sum (s:=univ) (fun i _ => y (c i)))
  have r := f _ _ q (G.nonneg _ s) (h _ s)
  have k : (t:ℝ)*reward c (fun i => w i-ε) = t*reward c w-t*(Fintype.card A:ℝ)*ε := by
    rw [reward,reward,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul];ring
  rw [k];exact r

end Stage

end
end EpsNets3D.Transversals.Switch
