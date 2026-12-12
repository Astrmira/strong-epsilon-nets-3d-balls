module

public import EpsNets3D.ContinuousRanges
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace EpsNets3D
noncomputable section
open scoped Classical

/-- 强网必须取自输入点集。严格重范围约定只要求击中含点数大于 ε|P| 的范围。 -/
def StrongNet {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) (P N : Finset α) : Prop :=
  N ⊆ P ∧ ∀ A, ε * P.card < ((P.filter (ranges A)).card : ℝ) → ∃ z ∈ N, ranges A z

/-- 按含点数至少为 ε|P| 的通常约定定义强网。 -/
def StrongNetAtLeast {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) (P N : Finset α) : Prop :=
  N ⊆ P ∧ ∀ A, ε * P.card ≤ ((P.filter (ranges A)).card : ℝ) → ∃ z ∈ N, ranges A z

theorem StrongNetAtLeast.toStrict {α ρ : Type} {ranges : ρ → α → Prop} {ε : ℝ} {P N : Finset α}
    (h : StrongNetAtLeast ranges ε P N) : StrongNet ranges ε P N :=
  ⟨h.1, fun A hA => h.2 A hA.le⟩

/-- 任一正阈值下，输入点集自身是一张强网，取最小值的域非空。 -/
theorem self_strong_net {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) (he : 0 < ε) (P : Finset α) :
    StrongNet ranges ε P P := by
  classical
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro A h
  have hc : 0 < (P.filter (ranges A)).card := by
    exact_mod_cast (lt_of_le_of_lt (mul_nonneg he.le (Nat.cast_nonneg P.card)) h)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
  exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

end
end EpsNets3D
