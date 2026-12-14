module

public import EpsNetsAnalysis.Transversals.Switch.Stage

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] [DecidableEq B]

namespace Stage

variable (G : Stage A Ω) (F : Stage B Ω')

def through (G : Stage A Ω) (x : B → Ω) (z : A × B → C) (i : A) (j : B) :=
  z (back (G.chip ∘ x) i j)

def join (G : Stage A Ω) (F : Stage B Ω') : Stage (A × B) ((B → Ω) × (A → Ω')) where
  law := (product fun _ => G.law).both (product fun _ => F.law)
  chip u := chain (G.chip ∘ u.1) (F.chip ∘ u.2)
  toll u z := (∑ j,G.toll (u.1 j) (row z j)) +
    ∑ i,F.toll (u.2 i) (through G u.1 z i)
  positive := fun _ _ => add_nonneg (sum_nonneg fun _ _ => G.positive ..)
    (sum_nonneg fun _ _ => F.positive ..)

variable (c : A × B → Mark) (s : A × B → ℕ)

theorem join_payout (x : B → Ω) (y : A → Ω') :
    (G.join F).payout c s (x,y) =
      (∑ j,G.payout (row c j) (row s j) (x j)) +
      ∑ i,F.payout (mid (G.chip ∘ x) c i) (step (G.chip ∘ x) c s i) (y i) := by
  simp only [payout,join,earned_chain,sum_add_distrib]
  exact add_add_add_comm ..

theorem add_reward (G : B → Chip A) (w : Mark → ℝ) (t r : ℕ) :
    ((t+r:ℕ):ℝ)*reward c w =
    (∑ j,(t:ℝ)*reward (row c j) w)+(∑ i,(r:ℝ)*reward (mid G c i) w) := by
  simp only [reward,←mul_sum,total_chain,Nat.cast_add,add_mul,row]
  congr 2
  rw [Fintype.sum_prod_type,sum_comm]

theorem join_score (x : B → Ω) (y : A → Ω') (w : Mark → ℝ) (t r : ℕ) (η : ℝ) :
    η*(((t+r:ℕ):ℝ)*reward c w-(G.join F).payout c s (x,y)) =
      (∑ j,η*((t:ℝ)*reward (row c j) w-G.payout (row c j) (row s j) (x j))) +
      ∑ i,η*((r:ℝ)*reward (mid (G.chip ∘ x) c i) w-
        F.payout (mid (G.chip ∘ x) c i) (step (G.chip ∘ x) c s i) (y i)) := by
  rw [add_reward c (G.chip ∘ x),join_payout]
  simp only [←mul_sum,sum_sub_distrib]
  ring

end Stage

end
end EpsNets3D.Transversals.Switch
