module

public import EpsNetsAnalysis.Transversals.Alteration
public import EpsNetsAnalysis.PrescribedSize

@[expose] public section

namespace EpsNets3D.Transversals.Grid
noncomputable section
open scoped Classical
open Finset


open BinaryGrid Substitution
variable {α ρ : Type} {R : ρ → α → Prop} {N k d : ℕ} {t : ℝ}

theorem least {ε : ℝ} (R : ρ → α → Prop) (e : 0 < ε) {P : Finset α} (p : P.Nonempty) :
    ∃ U, StrongNetAtLeast R ε P U ∧ U.card = smallestStrongNet R ε P := by
  have v : {k | ∃ U, StrongNetAtLeast R ε P U ∧ U.card = k}.Nonempty :=
    ⟨_,_,self_strong_net_at_least R e p,rfl⟩
  exact Nat.sInf_mem v

theorem least_size {ε : ℝ} (R : ρ → α → Prop) (e : 0 < ε) {P : Finset α} (p : P.Nonempty) :
    smallestStrongNet R ε P ≤ P.card := by
  obtain ⟨U,h,c⟩ := least R e p
  exact c.ge.trans (card_le_card h.1)

theorem fixed_bdd (R : ρ → α → Prop) (a : 0 < N) (b : 0 < k) :
    BddAbove (fixedSizes R N k) := by
  refine ⟨N,?_⟩
  rintro _ ⟨P,n,rfl⟩
  exact (least_size R (by positivity) (card_pos.mp (a.trans_eq n.symm))).trans_eq n

theorem H_ge (b : 0 < k) {P : Finset α} (a : P.Nonempty)
    (f : ∀ U, StrongNetAtLeast R ((k:ℝ)/P.card) P U → t ≤ U.card) :
    t ≤ (H R P.card k : ℝ) := by
  have n := card_pos.mpr a
  obtain ⟨U,w,c⟩ := least R (by positivity : (0:ℝ) < k/P.card) a
  exact (f U w).trans (Nat.cast_le.mpr
    (le_csSup (fixed_bdd R n b) ⟨P,rfl,c.symm⟩))

theorem H_witness [Infinite α] (R : ρ → α → Prop) (a : 0 < N) (b : 0 < k) :
    ∃ P : Finset α, P.card = N ∧ smallestStrongNet R ((k:ℝ)/N) P = H R N k := by
  obtain ⟨P,c⟩ := Infinite.exists_subset_card_eq α N
  exact Nat.sSup_mem (show (fixedSizes R N k).Nonempty from ⟨_,P,c,rfl⟩) (fixed_bdd R a b)

theorem H_le [Infinite α] (a : 0 < N) (b : 0 < k)
    (f : ∀ P : Finset α, P.card = N → ∃ U, StrongNetAtLeast R ((k:ℝ)/N) P U ∧ (U.card:ℝ) ≤ t) :
    (H R N k : ℝ) ≤ t := by
  obtain ⟨P,n,g⟩ := H_witness R a b
  obtain ⟨U,h,c⟩ := f P n
  rw [←g]
  exact (Nat.cast_le.mpr (Nat.sInf_le
    (show U.card ∈ {i | ∃ V, StrongNetAtLeast R ((k:ℝ)/N) P V ∧ V.card = i} from
      ⟨_,h,rfl⟩))).trans c

theorem H_cap [Infinite α] (R : ρ → α → Prop) (a : 0 < N) (b : 0 < k) :
    H R N k ≤ N := by
  obtain ⟨P,n,g⟩ := H_witness R a b
  rw [←g]
  exact (least_size R (by positivity) (card_pos.mp (a.trans_eq n.symm))).trans_eq n

end
end EpsNets3D.Transversals.Grid
