module

public import EpsNets3D.ProbabilisticLimInf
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

private theorem range_nodup (a n : ℕ) : (rangeFrom a n).Nodup := by
  induction n generalizing a with
  | zero => simp [rangeFrom]
  | succ n ih =>
    rw [rangeFrom,List.nodup_cons]
    exact ⟨fun h => by have := (mem_rangeFrom_iff _ _ _).mp h; omega, ih _⟩

private theorem mask_card {α : Type} {n : ℕ} (P : Fin n → α) (hi : Function.Injective P)
    (Q : α → Prop) :
    ((rangeFrom 0 n).filter (fun i => if h : i < n then decide (Q (P ⟨i,h⟩)) else false)).length =
      ((Finset.univ.image P).filter Q).card := by
  classical
  let A := Finset.univ.filter (fun i => Q (P i))
  let l := (rangeFrom 0 n).filter (fun i => if h : i < n then decide (Q (P ⟨i,h⟩)) else false)
  have hl : l.Nodup := List.Pairwise.filter _ (range_nodup 0 n)
  have heq : l.toFinset = A.image Fin.val := by
    ext i
    by_cases h : i < n
    · simp [l,A,mem_rangeFrom0_iff,h,Finset.mem_image]
      constructor
      · intro hn; exact ⟨⟨i,h⟩,hn,rfl⟩
      · rintro ⟨⟨j,hj⟩,hn,hji⟩; cases hji; exact hn
    · simp [l,A,mem_rangeFrom0_iff,h,Finset.mem_image]
      intro j hj; exact fun hji => h (hji ▸ j.isLt)
  have hset : A.image P = (Finset.univ.image P).filter Q := by
    ext x; simp [A, Finset.mem_image]; aesop
  change l.length = _
  rw [← List.toFinset_card_of_nodup hl, heq, Finset.card_image_of_injective _ Fin.val_injective,
      ← hset, Finset.card_image_of_injective _ hi]

private theorem filter_le_size {α : Type} (A N : Finset α) (Q : α → Prop)
    (h : ∀ x, Q x → x ∈ N) : (A.filter Q).card ≤ N.card :=
  Finset.card_le_card fun x hx => h x (Finset.mem_filter.mp hx).2

/-- 把按标号排除布尔掩码的下界推送到原始有限点集上的任意强网。 -/
private theorem lift_net {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ)
    (n r s : ℕ) (P : Fin n → α) (hi : Function.Injective P) (heavy : ε*n < r)
    (hno : ¬ ∃ S : Fin n → Bool,
      ((rangeFrom 0 n).filter (fun i => if hi : i < n then S ⟨i,hi⟩ else false)).length ≤ s ∧
      ∀ A, r ≤ ((rangeFrom 0 n).filter (fun i => if hi : i < n then decide (ranges A (P ⟨i,hi⟩)) else false)).length →
        ∃ i, S i = true ∧ ranges A (P i)) :
    ∃ pts : Finset α, pts.card = n ∧ ∀ N, StrongNet ranges ε pts N → s < N.card := by
  classical
  let pts := Finset.univ.image P
  have hcard : pts.card = n := by simp [pts,Finset.card_image_of_injective _ hi]
  refine ⟨pts,hcard,?_⟩
  intro N hN
  by_contra! hsmall
  apply hno
  refine ⟨fun i => @decide _ (Classical.propDecidable (P i ∈ N)), ?_, ?_⟩
  · apply (mask_card P hi (· ∈ N)).le.trans
    exact (filter_le_size pts N (fun z => z ∈ N) (fun _ hx => hx)).trans hsmall
  · intro A hA
    rw [mask_card P hi (ranges A)] at hA
    obtain ⟨z,hz,hzA⟩ := hN.2 A (by rw [hcard]; exact heavy.trans_le (by exact_mod_cast hA))
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hN.1 hz)
    exact ⟨i,by simpa using hz,hzA⟩

theorem hard_sample_to_finsets (ε : ℝ) (n r s : ℕ) (heavy : ε*n < r) (h : HardSample ℝ n r s) :
    (∃ pts : Finset (ℝ × ℝ), pts.card = n ∧ ∀ N, StrongNet AxisBox.contains ε pts N → s < N.card) ∧
    (∃ pts : Finset (ℝ × ℝ), pts.card = n ∧ ∀ N, StrongNet ContinuousAxisEllipse2.contains ε pts N → s < N.card) ∧
    (∃ pts : Finset (ℝ × ℝ × ℝ), pts.card = n ∧ ∀ N, StrongNet ContinuousBall3.contains ε pts N → s < N.card) := by
  obtain ⟨P2,P3,h2,h3,hR,hE,hB⟩ := h
  exact ⟨lift_net _ ε n r s P2 (fun _ _ => h2 _ _) heavy hR,
         lift_net _ ε n r s P2 (fun _ _ => h2 _ _) heavy hE,
         lift_net _ ε n r s P3 (fun _ _ => h3 _ _) heavy hB⟩

end
end EpsNets3D
