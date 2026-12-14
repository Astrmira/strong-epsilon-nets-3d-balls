module

public import EpsNetsAnalysis.Transversals.Sample.Charge

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

open Mark

namespace Sample
variable {J I α ρ : Type} {R : ρ → α → Prop} {b M N : ℕ} {G : Chip A} {P : Finset A}

variable [Fintype A] [DecidableEq A] [Fintype J]

def value (G : Chip A) (P S : Finset A) (x : A) := (G.best (paintSet P S) x:ℝ)

/-- 任意强网诱导一族遗漏集。每次都可选不同的终点，但必须共用起点。 -/
structure Covered (G : Chip A) (P : Finset A) (b M : ℕ) (S : J → Finset A)
    (cost target : ℝ) : Prop where
  sub : ∀ j,S j ⊆ P
  spend : (∑ j, ((P.card:ℝ)-(S j).card)) ≤ cost
  avoid : ∀ (a : Fin b ↪ J) (x : A), (∑ k, value G P (S (a k)) x)*M < target

variable {S : J → Finset A} {cost target ε : ℝ}

theorem Frame.bound (F : Frame R b G P J M N) {U : Finset α}
    (h : StrongNetAtLeast R ε F.X U) :
    Covered G P b M (F.omitted U) U.card (ε*N) where
  sub := F.subset U
  spend := by
    have v := Nat.cast_le (α:=ℝ) |>.mpr (F.cost U)
    rw [Nat.cast_sum] at v
    refine le_trans (le_of_eq ?_) v
    exact sum_congr rfl (fun i _ => (Nat.cast_sub (card_le_card (F.subset U i))).symm)
  avoid a x := by
    obtain ⟨Q,e,l⟩ := F.avoid U a x
    have t : ((F.X.filter (R Q)).card:ℝ) < ε*F.X.card := by
      by_contra! c
      obtain ⟨p,w,r⟩ := h.2 Q c
      exact e p (h.1 w) r w
    rw [F.count] at t
    apply lt_of_le_of_lt _ t
    unfold value
    exact_mod_cast l

theorem Frame.threshold (F : Frame R b G P J M N) {U : Finset α} (p : 0 < N)
    (h : StrongNetAtLeast R (target/N) F.X U) :
    Covered G P b M (F.omitted U) U.card target := by
  simpa only [div_mul_cancel₀ _ (Nat.cast_pos.mpr p : (0:ℝ)<N).ne'] using F.bound h

theorem Covered.amount (c : Covered G P b M S cost target) :
    (Fintype.card J:ℝ)*P.card - cost ≤ ∑ j, ((S j).card:ℝ) := by
  have p := c.spend
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at p
  linarith

theorem total (G : Chip A) (P S : Finset A) :
    tableSum G P S ≤ ∑ i, value G P S i :=
  sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)

end Sample

end Wire

end
end EpsNets3D.Transversals.Switch
