module

public import EpsNets3D.SaddleAndCantor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset
open scoped BigOperators Classical

/-- 从实际的顶点对和维面双计数推出非棱关联界。每个非棱对至多属于两个维面。 -/
theorem nonedge_facet_double_count {α β : Type} [DecidableEq α] (points : Finset α) (facets : Finset β)
    (vertices : β → Finset α) (edges : Finset (Finset α))
    (inside : ∀ f ∈ facets, vertices f ⊆ points)
    (hedges : edges ⊆ points.powersetCard 2)
    (atMostTwo : ∀ t ∈ points.powersetCard 2 \ edges,
       (facets.filter (fun f => t ⊆ vertices f)).card ≤ 2) :
    (∑ f ∈ facets, (((vertices f).powersetCard 2 \ edges).card)) ≤
      2*(points.card.choose 2 - edges.card) := by
  classical
  let pairs := points.powersetCard 2 \ edges
  have hf (f : β) (h : f ∈ facets) : (vertices f).powersetCard 2 \ edges = pairs.filter (· ⊆ vertices f) := by
    ext t
    simp only [pairs,mem_sdiff,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hv,ht⟩,he⟩; exact ⟨⟨⟨hv.trans (inside f h),ht⟩,he⟩,hv⟩
    · rintro ⟨⟨⟨_,ht⟩,he⟩,hv⟩; exact ⟨⟨hv,ht⟩,he⟩
  calc
    _ = ∑ f ∈ facets, (pairs.filter (· ⊆ vertices f)).card := by
      apply sum_congr rfl; intro f h; rw [hf f h]
    _ = ∑ t ∈ pairs, (facets.filter (fun f => t ⊆ vertices f)).card := by
      simp only [card_filter]; exact sum_comm
    _ ≤ ∑ _t ∈ pairs, 2 := sum_le_sum (fun t ht => atMostTwo t ht)
    _ = _ := by simp [pairs,card_sdiff_of_subset hedges,card_powersetCard,Nat.mul_comm]

/-- 顶点、棱、二维面和维面的关联版本。Euler 关系与脊面次数仍是明确的几何输入。 -/
theorem rich_facets_of_face_data {α β : Type} [DecidableEq α] (points : Finset α) (facets : Finset β)
    (vertices : β → Finset α) (edges : Finset (Finset α)) (ridges : β → ℕ) (f₂ r : ℕ)
    (hr : 3 ≤ r) (h4 : ∀ f ∈ facets, 4 ≤ (vertices f).card)
    (inside : ∀ f ∈ facets, vertices f ⊆ points)
    (hedges : edges ⊆ points.powersetCard 2)
    (htwo : ∀ t ∈ points.powersetCard 2 \ edges, (facets.filter (fun f => t ⊆ vertices f)).card ≤ 2)
    (eulerF : ∀ f ∈ facets, ((vertices f).card:ℝ) - (((vertices f).powersetCard 2 ∩ edges).card:ℝ) + ridges f = 2)
    (ridgeSum : (∑ f ∈ facets, ridges f) = 2*f₂)
    (euler4 : (points.card:ℝ) - edges.card + f₂ - facets.card = 0) :
    (r:ℝ)^2*(facets.filter (fun f => r ≤ (vertices f).card)).card ≤ 8*points.card*((points.card:ℝ)-3) := by
  classical
  let K (f : β) : ℝ := (vertices f).card
  let D (f : β) : ℕ := ((vertices f).powersetCard 2 \ edges).card
  have H := nonedge_facet_double_count points facets vertices edges inside hedges htwo
  have hecard : edges.card ≤ points.card.choose 2 := by simpa [card_powersetCard] using card_le_card hedges
  have hD : (∑ f ∈ facets, (D f:ℝ)) ≤ 2*((points.card.choose 2:ℝ)-edges.card) := by
    exact_mod_cast H
  have hA (f : β) (hf : f ∈ facets) : K f*(K f-3) = 2*(D f:ℝ) + 2*(ridges f:ℝ) - 4 := by
    have hc := card_sdiff_add_card_inter ((vertices f).powersetCard 2) edges
    rw [card_powersetCard] at hc
    have h : (D f:ℝ) + (((vertices f).powersetCard 2 ∩ edges).card:ℝ) = ((vertices f).card.choose 2:ℝ) := by exact_mod_cast hc
    rw [Nat.cast_choose_two] at h
    dsimp [K]; linarith only [h,eulerF f hf]
  have hSum : (∑ f ∈ facets, K f*(K f-3)) ≤ 2*points.card*((points.card:ℝ)-3) := by
    rw [sum_congr rfl hA]
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
    have hR : (∑ f ∈ facets, (ridges f:ℝ)) = 2*f₂ := by exact_mod_cast ridgeSum
    rw [hR]; simp only [sum_const,nsmul_eq_mul]; rw [Nat.cast_choose_two] at hD
    nlinarith only [hD,euler4]
  have hterm (f : β) (hf : f ∈ facets) :
      (if r ≤ (vertices f).card then (r:ℝ)^2 else 0) ≤ 4*(K f*(K f-3)) := by
    have hk := h4 f hf
    have hKR : (4:ℝ) ≤ K f := by dsimp [K]; exact_mod_cast hk
    split_ifs with he
    · have hI := r_sq_le_four_k_k_minus_3 (r:Int) ((vertices f).card:Int) (by omega) (by omega) (by omega)
      dsimp [K]; rw [pow_two]; exact_mod_cast hI
    · exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hS := sum_le_sum hterm
  rw [← mul_sum] at hS
  have hcount : (∑ f ∈ facets, if r ≤ (vertices f).card then (r:ℝ)^2 else 0) =
      (r:ℝ)^2*(facets.filter (fun f => r ≤ (vertices f).card)).card := by
    rw [← sum_filter]; simp [mul_comm]
  rw [hcount] at hS; linarith only [hSum,hS]

/-- 矩曲线上两对分离的相邻标号，由同一仿射超平面精确支撑。 -/
def moment4 (x : ℝ) : ℝ × ℝ × ℝ × ℝ := (x,x^2,x^3,x^4)

theorem consecutive_pairs_support (i j : ℕ) (_hij : i+1 < j) :
    ∃ a b c d : ℝ, ∀ t : ℕ,
      let v := moment4 (t:ℝ)
      let h := a+b*v.1+c*v.2.1+d*v.2.2.1+v.2.2.2
      0 ≤ h ∧ (h=0 ↔ t=i ∨ t=i+1 ∨ t=j ∨ t=j+1) := by
  let u : ℝ := i
  let w : ℝ := j
  refine ⟨u*(u+1)*w*(w+1), -(u*(u+1)*(2*w+1)+w*(w+1)*(2*u+1)),
    u*(u+1)+w*(w+1)+(2*u+1)*(2*w+1), -(2*u+1+2*w+1), ?_⟩
  intro t
  dsimp only [moment4]
  have he : u*(u+1)*w*(w+1) + -(u*(u+1)*(2*w+1)+w*(w+1)*(2*u+1))*(t:ℝ) +
      (u*(u+1)+w*(w+1)+(2*u+1)*(2*w+1))*(t:ℝ)^2 + -(2*u+1+2*w+1)*(t:ℝ)^3+(t:ℝ)^4 =
      ((t:ℝ)-u)*((t:ℝ)-(u+1))*(((t:ℝ)-w)*((t:ℝ)-(w+1))) := by ring
  rw [he]
  have hpos (k : ℕ) : 0 ≤ ((t:ℝ)-k)*((t:ℝ)-(k+1)) := by
    rcases le_or_gt t k with hh|hh
    · have ht : (t:ℝ) ≤ k := by exact_mod_cast hh
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
    · have ht : (k:ℝ)+1 ≤ t := by exact_mod_cast (show k+1 ≤ t by omega)
      apply mul_nonneg <;> linarith
  refine ⟨mul_nonneg (hpos i) (hpos j),?_⟩
  simp only [u,w,mul_eq_zero,sub_eq_zero]
  norm_cast
  tauto
end
end EpsNets3D
