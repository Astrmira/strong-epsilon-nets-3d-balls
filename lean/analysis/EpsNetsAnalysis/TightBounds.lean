module

public import EpsNetsAnalysis.GrowthGeometry
public import Mathlib.Data.EReal.Operations

@[expose] public section

namespace EpsNets3D
noncomputable section
open scoped Classical

theorem self_strong_net_at_least {α ρ : Type} (ranges : ρ → α → Prop)
    {ε : ℝ} (he : 0 < ε) {P : Finset α} (hne : P.Nonempty) : StrongNetAtLeast ranges ε P P := by
  classical
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro A hA
  have h : 0 < (P.filter (ranges A)).card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos he (by exact_mod_cast Finset.card_pos.mpr hne)) hA
  obtain ⟨z,hz⟩ := Finset.card_pos.mp h
  exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

/-- 常用非严格阈值下，一份输入上最小强网的实际整数大小。 -/
def smallestStrongNet {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) (P : Finset α) : ℕ :=
  sInf {k : ℕ | ∃ N : Finset α, StrongNetAtLeast ranges ε P N ∧ N.card = k}

/-- 论文的 F(ε)，先在每个非空有限点集上取最小网，再对点集取上确界。 -/
def extremalStrongNetSize {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) : EReal :=
  ⨆ P : {S : Finset α // S.Nonempty}, ((smallestStrongNet ranges ε P.val : ℝ) : EReal)

/-- 从严格重范围的有限见证，推到论文中按非严格阈值定义的极值。 -/
theorem extremal_from_strict {α ρ : Type} {ranges : ρ → α → Prop} {ε L : ℝ}
    (he : 0 < ε) {P : Finset α} (hp : P.Nonempty)
    (h : ∀ N, StrongNet ranges ε P N → L ≤ N.card) :
    (L:EReal) ≤ extremalStrongNetSize ranges ε := by
  let sizes := {k : ℕ | ∃ N : Finset α, StrongNetAtLeast ranges ε P N ∧ N.card = k}
  have hs : sizes.Nonempty := ⟨P.card,P,self_strong_net_at_least ranges he hp,rfl⟩
  obtain ⟨N,hN,hc⟩ := Nat.sInf_mem hs
  have hk : N.card = smallestStrongNet ranges ε P := hc
  have le := h N hN.toStrict
  rw [hk] at le
  exact (EReal.coe_le_coe_iff.mpr le).trans (le_iSup_of_le ⟨P,hp⟩ le_rfl)

open BinaryGrid in
theorem primal_logarithmic_extremal {ε δ : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) (hδ : 0 < δ) :
    (logBound ε : EReal) ≤ extremalStrongNetSize Triangle.contains ε ∧
    (logBound ε : EReal) ≤ extremalStrongNetSize Triangle.trimmed ε ∧
    (logBound ε : EReal) ≤ extremalStrongNetSize (ContinuousAxisEllipse2.contains (F := ℝ)) ε ∧
    (logBound ε : EReal) ≤ extremalStrongNetSize tangentContains ε ∧
    (logBound ε : EReal) ≤ extremalStrongNetSize (ContinuousBall3.contains (F := ℝ)) ε ∧
    (logBound ε : EReal) ≤ extremalStrongNetSize (restrictedContains δ) ε := by
  obtain ⟨⟨_,_,a,b,_,_⟩,⟨_,c,d,_⟩,⟨_,_,e,f,_⟩⟩ := primal_logarithmic he hu hδ
  exact ⟨extremal_from_strict he a.1 a.2,extremal_from_strict he b.1 b.2,
    extremal_from_strict he c.1 c.2,extremal_from_strict he d.1 d.2,
    extremal_from_strict he e.1 e.2,extremal_from_strict he f.1 f.2⟩

theorem extremal_from_upper {α ρ : Type} {R : ρ → α → Prop} {ε : ℝ} (g : SampleBound.Growth R 25)
    (he : 0 < ε) (hu : ε ≤ 1) :
    extremalStrongNetSize R ε ≤ (SampleBound.upper ε : EReal) := by
  apply iSup_le
  intro P
  obtain ⟨N,hN,hc⟩ := g.net he hu P.val P.property
  have h : smallestStrongNet R ε P.val ≤ N.card :=
    Nat.sInf_le (s := {k : ℕ | ∃ Z, StrongNetAtLeast R ε P.val Z ∧ Z.card = k}) ⟨N,hN,rfl⟩
  exact EReal.coe_le_coe_iff.mpr ((Nat.cast_le.mpr h).trans hc)

open BinaryGrid in
def TightLog {α ρ : Type} (R : ρ → α → Prop) (ε : ℝ) : Prop :=
  (logBound ε : EReal) ≤ extremalStrongNetSize R ε ∧
    extremalStrongNetSize R ε ≤ ((24576 * lg (1/ε) / ε : ℝ) : EReal)

open BinaryGrid SampleBound in
theorem primal_tight_logarithmic {ε δ : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) (hδ : 0 < δ) :
    TightLog Triangle.contains ε ∧ TightLog Triangle.trimmed ε ∧
    TightLog (ContinuousAxisEllipse2.contains (F := ℝ)) ε ∧ TightLog tangentContains ε ∧
    TightLog (ContinuousBall3.contains (F := ℝ)) ε ∧ TightLog (restrictedContains δ) ε := by
  have step {α ρ : Type} {R : ρ → α → Prop} (g : Growth R 25)
      (lo : (logBound ε : EReal) ≤ extremalStrongNetSize R ε) : TightLog R ε := by
    have h := lg_mono (by norm_num : (0:ℝ) < 2^1)
      (show (2:ℝ)^1 ≤ 1/ε by rw [le_div_iff₀ he,pow_one]; linarith)
    rw [lg_pow,Nat.cast_one] at h
    exact ⟨lo,(extremal_from_upper g he (by linarith)).trans
      (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (by linarith) he.le))⟩
  obtain ⟨a,b,c,d,e,f⟩ := primal_logarithmic_extremal he hu hδ
  exact ⟨step triangles a,step trimmed b,step ellipses c,
    step (ellipses.restrict (fun q : ℝ × {b : ℝ // 1 ≤ b} =>
      tangentEllipse q.1 q.2.val (zero_lt_one.trans_le q.2.property))) d,
    step balls e,step (balls.restrict (fun C : {C // Restricted δ C} => C.val)) f⟩

end
end EpsNets3D
