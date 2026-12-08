/-
Copyright (c) 2026 HuaKongLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HuaKongLean
-/
module

public import HuaKongLean.Campaigns.Ball3DEpsNet.Challenge
public import HuaKongLean.Core.Geometry.RadonParaboloid
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 3: Tetrahedral Perturbation, Four-Tier Separations, & `ℤ³` Ball Ladder Above `2/ε`

Formalizes Theorem 1.3:
- **Proposition 5.1 & Lemma 5.2**: Universal `r = 2` ceiling `2(N - 1) / N = 2 - 2 / N < 2`,
  exact quadratic-absorbing tetrahedral circumsphere perturbation identity, and two-ball squared
  potential subtraction affine linearity.
- **Theorem 1.3(3) (Tiers 1–4)**: Closed-form rational and integer certificates across all four
  minimal-vertex separation tiers (`n* = 4` diamond `6/5`-fat ellipses; `n* = 5` regular
  tetrahedron + centroid realizing all `26 > 16` subsets of `H_{5,≤3}`; `n* = 5` rational `S³`
  unit vectors of denominator `43` shattered into all `32` spherical caps; `n* = 6` regular
  `4`-simplex + centroid realizing all `25` edges of `E_{25}`).
- **Theorem 1.3(1) & Table 4**: Full-sample `19`-point integer ball verification for all `10`
  witness balls of Table 4 on `P_{19,4} ⊂ ℤ³`, uniform `4×` vertex load `= 4` (`τ_LP = 19 / 4`),
  coplanar quadruple `{4, 19, 20, 23}` of `P_{25,6}`, and strict gap ladder
  `2 < 40/19 < 15/7 < 54/25 = 216/100`.
-/

@[expose] public section

namespace HuaKongLean.Campaigns.Ball3DEpsNet

/-- Proposition 5.1 & Lemma 5.2: universal `r = 2` bound, quadratic-absorbing perturbation,
and two-ball potential subtraction affine linearity. -/
theorem tetrahedral_perturbation_and_potential_diff :
    (∀ N : ℕ, 2 ≤ N →
      (2 : ℝ) * ((N : ℝ) - 1) / (N : ℝ) = 2 - 2 / (N : ℝ) ∧
      (2 : ℝ) * ((N : ℝ) - 1) / (N : ℝ) < 2) ∧
    (∀ (p cQ δc : ℝ × ℝ × ℝ) (RQ2 δρ η : ℝ),
      sqDist3 p (cQ.1 + η * δc.1, cQ.2.1 + η * δc.2.1, cQ.2.2 + η * δc.2.2) -
          (RQ2 + η * δρ + η ^ 2 * sqDist3 δc (0, 0, 0)) =
        (sqDist3 p cQ - RQ2) -
          η * (2 * (δc.1 * (p.1 - cQ.1) + δc.2.1 * (p.2.1 - cQ.2.1) +
            δc.2.2 * (p.2.2 - cQ.2.2)) + δρ)) ∧
    (∀ (x cU cV : ℝ × ℝ × ℝ) (RU2 RV2 : ℝ),
      (RU2 - sqDist3 x cU) - (RV2 - sqDist3 x cV) =
        2 * ((cU.1 - cV.1) * x.1 + (cU.2.1 - cV.2.1) * x.2.1 + (cU.2.2 - cV.2.2) * x.2.2) +
          (RU2 - RV2 - sqDist3 cU (0, 0, 0) + sqDist3 cV (0, 0, 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hne : (N : ℝ) ≠ 0 := ne_of_gt hpos
    have hid : (2 : ℝ) * ((N : ℝ) - 1) / (N : ℝ) = 2 - 2 / (N : ℝ) := by
      field_simp [hne]
    refine ⟨hid, ?_⟩
    rw [hid]
    have hq : (0 : ℝ) < 2 / (N : ℝ) := div_pos (by norm_num) hpos
    linarith
  · intro p cQ δc RQ2 δρ η
    unfold sqDist3
    ring
  · intro x cU cV RU2 RV2
    unfold sqDist3
    ring

/-- Half-vertex sign vectors `s_1..s_4 ∈ {±1}³` of the regular tetrahedron (`p_j = 2 s_j`). -/
private def tetraSignVec : Fin 5 → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 1)
  | 2 => (1, -1, -1)
  | 3 => (-1, 1, -1)
  | 4 => (-1, -1, 1)

/-- Closed-form integer ball witness `(c, R²)` cutting out any `S ∈ H_{5,≤3}` on `tier2Points`. -/
private def tier2BallWitness (S : Finset (Fin 5)) : (ℤ × ℤ × ℤ) × ℤ :=
  let T : Finset (Fin 5) := S.erase 0
  let vx : ℤ := ∑ j ∈ T, (tetraSignVec j).1
  let vy : ℤ := ∑ j ∈ T, (tetraSignVec j).2.1
  let vz : ℤ := ∑ j ∈ T, (tetraSignVec j).2.2
  if (0 : Fin 5) ∈ S then
    if T.card = 0 then ((0, 0, 0), 1)
    else if T.card = 1 then ((vx, vy, vz), 4)
    else ((vx, vy, vz), 9)
  else
    if T.card = 0 then ((10, 0, 0), 1)
    else
      let cx := 4 * vx
      let cy := 4 * vy
      let cz := 4 * vz
      ((cx, cy, cz), cx ^ 2 + cy ^ 2 + cz ^ 2)

private theorem tier2_all_dec :
    ∀ S : Finset (Fin 5), S.card ≤ 3 →
      0 < (tier2BallWitness S).2 ∧
      Finset.univ.filter (fun i : Fin 5 =>
        sqDist3Z (tier2Points i) (tier2BallWitness S).1 < (tier2BallWitness S).2) = S := by
  decide

/-- Scaled integer vectors `43 · v_i ∈ ℤ⁴` on `S³` for kernel-decidable cap verification. -/
private def tier3Vectors43Z : Fin 5 → Fin 4 → ℤ
  | 0 => fun | 0 => 43 | 1 => 0 | 2 => 0 | 3 => 0
  | 1 => fun | 0 => -11 | 1 => 24 | 2 => 24 | 3 => 24
  | 2 => fun | 0 => -11 | 1 => 24 | 2 => -24 | 3 => -24
  | 3 => fun | 0 => -11 | 1 => -24 | 2 => 24 | 3 => -24
  | 4 => fun | 0 => -11 | 1 => -24 | 2 => -24 | 3 => 24

/-- Closed-form integer cap `(u_Z, τ_Z)` shattering any `S ⊆ Fin 5` on `tier3Vectors43Z`. -/
private def tier3CapWitnessZ (S : Finset (Fin 5)) : (Fin 4 → ℤ) × ℤ :=
  let b : Fin 5 → ℤ := fun i => if i ∈ S then 1 else -1
  let B : ℤ := b 1 + b 2 + b 3 + b 4
  let u : Fin 4 → ℤ
    | 0 => 43 * (16 * b 0 - 4 * B)
    | 1 => 387 * (b 1 + b 2 - b 3 - b 4)
    | 2 => 387 * (b 1 - b 2 + b 3 - b 4)
    | 3 => 387 * (b 1 - b 2 - b 3 + b 4)
  (u, -176 * b 0 - 172 * B)

private theorem tier3_shatter_int_dec :
    (Finset.univ : Finset (Finset (Fin 5))).card = 32 ∧
    (∀ S : Finset (Fin 5),
      Finset.univ.filter (fun i : Fin 5 =>
        43 * (tier3CapWitnessZ S).2 <
          ∑ d : Fin 4, (tier3CapWitnessZ S).1 d * tier3Vectors43Z i d) = S) := by
  decide

private theorem tier3_unit_and_shatter :
    (∀ i : Fin 5, (∑ d : Fin 4, (tier3VectorsS3 i d) ^ 2) = 1) ∧
    (Finset.univ : Finset (Finset (Fin 5))).card = 32 ∧
    (∀ S : Finset (Fin 5),
      ∃ (u : Fin 4 → ℚ) (τ : ℚ),
        Finset.univ.filter (fun i : Fin 5 =>
          τ < ∑ d : Fin 4, u d * tier3VectorsS3 i d) = S) := by
  have hunit : ∀ i : Fin 5, (∑ d : Fin 4, (tier3VectorsS3 i d) ^ 2) = 1 := by
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i <;> (unfold tier3VectorsS3; norm_num)
  refine ⟨hunit, tier3_shatter_int_dec.1, ?_⟩
  intro S
  let uZ := (tier3CapWitnessZ S).1
  let τZ := (tier3CapWitnessZ S).2
  refine ⟨(fun d => (uZ d : ℚ)), (τZ : ℚ), ?_⟩
  rw [← tier3_shatter_int_dec.2 S]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrel :
      (∑ d : Fin 4, (uZ d : ℚ) * tier3VectorsS3 i d) =
        (((∑ d : Fin 4, uZ d * tier3Vectors43Z i d : ℤ) : ℚ)) / 43 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    push_cast
    fin_cases i <;> (unfold tier3VectorsS3 tier3Vectors43Z; ring)
  rw [hrel, lt_div_iff₀ (by norm_num : (0 : ℚ) < 43)]
  have hiff : ((τZ : ℚ) * 43 < (((∑ d : Fin 4, uZ d * tier3Vectors43Z i d : ℤ) : ℚ))) ↔
      (43 * τZ < ∑ d : Fin 4, uZ d * tier3Vectors43Z i d) := by
    rw [mul_comm (τZ : ℚ) 43]
    exact_mod_cast Iff.rfl
  exact hiff

/-- Closed-form integer vertex weights `L_Z : Fin 5 → ℤ` cutting out any `S ∈ E_{25}`. -/
private def tier4HalfspaceWitnessZ (S : Finset (Fin 6)) : Fin 5 → ℤ :=
  if (5 : Fin 6) ∉ S then
    fun i => if (⟨(i : ℕ), by omega⟩ : Fin 6) ∈ S then 4 else -7
  else
    fun i => if (⟨(i : ℕ), by omega⟩ : Fin 6) ∈ S then 9 else -2

private def simplexScaledEvalZ (L : Fin 5 → ℤ) (k : Fin 6) : ℤ :=
  if h : (k : ℕ) < 5 then 5 * L ⟨(k : ℕ), h⟩ else ∑ i : Fin 5, L i

private theorem tier4_e25_int_dec :
    (Finset.univ.filter (fun S : Finset (Fin 6) =>
      S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S))).card = 25 ∧
    (∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
      Finset.univ.filter (fun k : Fin 6 =>
        0 < simplexScaledEvalZ (tier4HalfspaceWitnessZ S) k) = S ∧
      ((5 : Fin 6) ∉ S → simplexScaledEvalZ (tier4HalfspaceWitnessZ S) 5 ≤ -2) ∧
      ((5 : Fin 6) ∈ S → simplexScaledEvalZ (tier4HalfspaceWitnessZ S) 5 = 1)) := by
  decide

private theorem tier4_e25_rat :
    (Finset.univ.filter (fun S : Finset (Fin 6) =>
      S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S))).card = 25 ∧
    (∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
      ∃ L : Fin 5 → ℚ,
        Finset.univ.filter (fun k : Fin 6 => 0 < simplexCentroidEval L k) = S ∧
        ((5 : Fin 6) ∉ S → simplexCentroidEval L 5 ≤ -2 / 5) ∧
        ((5 : Fin 6) ∈ S → simplexCentroidEval L 5 = 1 / 5)) := by
  refine ⟨tier4_e25_int_dec.1, ?_⟩
  intro S hS
  let LZ := tier4HalfspaceWitnessZ S
  let L : Fin 5 → ℚ := fun i => (LZ i : ℚ)
  have hdec := tier4_e25_int_dec.2 S hS
  have heval : ∀ k : Fin 6,
      simplexCentroidEval L k = ((simplexScaledEvalZ LZ k : ℤ) : ℚ) / 5 := by
    intro k
    unfold simplexCentroidEval simplexScaledEvalZ
    split_ifs with hk
    · dsimp [L]
      push_cast
      ring
    · dsimp [L]
      push_cast
      rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [← hdec.1]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval k]
    rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℚ) < 5)]
    exact_mod_cast Iff.rfl
  · intro hnot5
    rw [heval 5]
    have hle : ((simplexScaledEvalZ LZ 5 : ℤ) : ℚ) ≤ -2 := by exact_mod_cast hdec.2.1 hnot5
    linarith
  · intro hin5
    rw [heval 5]
    have heq : ((simplexScaledEvalZ LZ 5 : ℤ) : ℚ) = 1 := by exact_mod_cast hdec.2.2 hin5
    rw [heq]

/-- Tier 1 universal impossibility (`n* = 4`): no `4` points in `ℝ²` can be shattered into all
`16` subsets by planar open disks `ℬ₂`. -/
theorem tier1_disks_no_shatter_4 (P : Fin 4 → ℝ × ℝ) :
    ¬ ∀ S : Finset (Fin 4),
      ∃ (c : ℝ × ℝ) (R2 : ℝ),
        ∀ i : Fin 4, ((P i).1 - c.1) ^ 2 + ((P i).2 - c.2) ^ 2 < R2 ↔ i ∈ S := by
  intro hshat
  let pv : Fin 4 → Fin 2 → ℝ := fun i d => if (d : ℕ) = 0 then (P i).1 else (P i).2
  obtain ⟨γ, ⟨s₀, hs₀⟩, hsum, hcoord⟩ :=
    HuaKongLean.Core.Geometry.radon_affine_dependence 2 pv
  have hx : (∑ i : Fin 4, γ i * (P i).1) = 0 := by simpa [pv] using hcoord 0
  have hy : (∑ i : Fin 4, γ i * (P i).2) = 0 := by simpa [pv] using hcoord 1
  let _ : DecidablePred (fun i : Fin 4 => 0 < γ i) := Classical.decPred _
  let S₁ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => 0 < γ i)
  let S₂ : Finset (Fin 4) := Finset.univ \ S₁
  obtain ⟨c₁, R₁, hc₁⟩ := hshat S₁
  obtain ⟨c₂, R₂, hc₂⟩ := hshat S₂
  let Δ : Fin 4 → ℝ := fun i =>
    (R₁ - (((P i).1 - c₁.1) ^ 2 + ((P i).2 - c₁.2) ^ 2)) -
      (R₂ - (((P i).1 - c₂.1) ^ 2 + ((P i).2 - c₂.2) ^ 2))
  have hΔ_sum : (∑ i : Fin 4, γ i * Δ i) = 0 := by
    have hlin : (∑ i : Fin 4, γ i * Δ i) =
        2 * (c₁.1 - c₂.1) * (∑ i : Fin 4, γ i * (P i).1) +
          2 * (c₁.2 - c₂.2) * (∑ i : Fin 4, γ i * (P i).2) +
          (R₁ - R₂ - (c₁.1 ^ 2 + c₁.2 ^ 2) + (c₂.1 ^ 2 + c₂.2 ^ 2)) * (∑ i : Fin 4, γ i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [Δ]
      ring
    rw [hlin, hx, hy, hsum]
    ring
  have hterm_nonneg : ∀ i : Fin 4, 0 ≤ γ i * Δ i := by
    intro i
    by_cases hpos : 0 < γ i
    · have hi₁ : ((P i).1 - c₁.1) ^ 2 + ((P i).2 - c₁.2) ^ 2 < R₁ :=
        (hc₁ i).mpr (by simp [S₁, hpos])
      have hi₂ : ¬ (((P i).1 - c₂.1) ^ 2 + ((P i).2 - c₂.2) ^ 2 < R₂) := by
        intro h2
        have hm := (hc₂ i).mp h2
        simp [S₂, S₁, hpos] at hm
      have hΔpos : 0 < Δ i := by dsimp [Δ]; linarith [not_lt.mp hi₂]
      exact le_of_lt (mul_pos hpos hΔpos)
    · have hle : γ i ≤ 0 := not_lt.mp hpos
      have hi₁ : ¬ (((P i).1 - c₁.1) ^ 2 + ((P i).2 - c₁.2) ^ 2 < R₁) := by
        intro h1
        have hm := (hc₁ i).mp h1
        simp [S₁, hpos] at hm
      have hi₂ : ((P i).1 - c₂.1) ^ 2 + ((P i).2 - c₂.2) ^ 2 < R₂ :=
        (hc₂ i).mpr (by simp [S₂, S₁, hpos])
      have hΔneg : Δ i < 0 := by dsimp [Δ]; linarith [not_lt.mp hi₁]
      exact mul_nonneg_of_nonpos_of_nonpos hle (le_of_lt hΔneg)
  have hterm_pos : 0 < γ s₀ * Δ s₀ := by
    by_cases hpos : 0 < γ s₀
    · have hi₁ : ((P s₀).1 - c₁.1) ^ 2 + ((P s₀).2 - c₁.2) ^ 2 < R₁ :=
        (hc₁ s₀).mpr (by simp [S₁, hpos])
      have hi₂ : ¬ (((P s₀).1 - c₂.1) ^ 2 + ((P s₀).2 - c₂.2) ^ 2 < R₂) := by
        intro h2
        have hm := (hc₂ s₀).mp h2
        simp [S₂, S₁, hpos] at hm
      exact mul_pos hpos (by dsimp [Δ]; linarith [not_lt.mp hi₂])
    · have hlt : γ s₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs₀
      have hi₁ : ¬ (((P s₀).1 - c₁.1) ^ 2 + ((P s₀).2 - c₁.2) ^ 2 < R₁) := by
        intro h1
        have hm := (hc₁ s₀).mp h1
        simp [S₁, hpos] at hm
      have hi₂ : ((P s₀).1 - c₂.1) ^ 2 + ((P s₀).2 - c₂.2) ^ 2 < R₂ :=
        (hc₂ s₀).mpr (by simp [S₂, S₁, hpos])
      exact mul_pos_of_neg_of_neg hlt (by dsimp [Δ]; linarith [not_lt.mp hi₁])
  have h0 := hterm_nonneg 0
  have h1 := hterm_nonneg 1
  have h2 := hterm_nonneg 2
  have h3 := hterm_nonneg 3
  rw [Fin.sum_univ_four] at hΔ_sum
  fin_cases s₀ <;> (dsimp at hterm_pos; linarith)

private theorem horizontal_alternating_impossible
    {x₀ x₁ x₂ cx y₀ cy a2 b2 : ℝ} (hb2 : 0 < b2)
    (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (hin0 : (x₀ - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2 < a2 * b2)
    (hin2 : (x₂ - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2 < a2 * b2)
    (hout1 : a2 * b2 ≤ (x₁ - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2) : False := by
  have hm0 : (x₀ - cx) ^ 2 * b2 < (x₁ - cx) ^ 2 * b2 := by linarith
  have hm2 : (x₂ - cx) ^ 2 * b2 < (x₁ - cx) ^ 2 * b2 := by linarith
  have hs0 : (x₀ - cx) ^ 2 < (x₁ - cx) ^ 2 := by nlinarith
  have hs2 : (x₂ - cx) ^ 2 < (x₁ - cx) ^ 2 := by nlinarith
  have hcx1 : 2 * cx < x₁ + x₀ := by nlinarith
  have hcx2 : x₁ + x₂ < 2 * cx := by nlinarith
  linarith

/-- Tier 2 universal impossibility (`n* = 5`): no `5` points in `ℝ²` can realize all `26` subsets
of `H_{5,≤3} = {S ⊆ Fin 5 : |S| ≤ 3}` via axis-parallel open ellipses `ℰ_axis`. -/
theorem tier2_ellipses_no_realize_h5_le3 (P : Fin 5 → ℝ × ℝ) :
    ¬ ∀ S : Finset (Fin 5), S.card ≤ 3 →
      ∃ (cx cy a2 b2 : ℝ),
        0 < a2 ∧ 0 < b2 ∧
        ∀ i : Fin 5,
          (((P i).1 - cx) ^ 2 * b2 + ((P i).2 - cy) ^ 2 * a2 < a2 * b2) ↔ i ∈ S := by
  intro hreal
  have hinjP : Function.Injective P := by
    intro i j hEq
    by_contra hij
    obtain ⟨cx, cy, a2, b2, _, _, hiff⟩ := hreal {i} (by simp)
    have hi : ((P i).1 - cx) ^ 2 * b2 + ((P i).2 - cy) ^ 2 * a2 < a2 * b2 :=
      (hiff i).mpr (by simp)
    rw [hEq] at hi
    have hj : j ∈ ({i} : Finset (Fin 5)) := (hiff j).mp hi
    exact hij (Finset.mem_singleton.mp hj).symm
  let z : Fin 6 → Fin 5 → ℝ := fun s t =>
    if hs : (s : ℕ) < 5 then
      let q := P ⟨(s : ℕ), hs⟩
      match (t : ℕ) with
      | 0 => 1
      | 1 => q.1
      | 2 => q.2
      | 3 => q.1 ^ 2
      | _ => q.2 ^ 2
    else
      if (t : ℕ) = 3 then -1 else 0
  obtain ⟨δ, ⟨sd, hsd⟩, hrel⟩ :=
    HuaKongLean.Core.Geometry.exists_nontrivial_linear_relation 5 z
  have hz_cast (i : Fin 5) (t : Fin 5) :
      z i.castSucc t =
        match (t : ℕ) with
        | 0 => 1
        | 1 => (P i).1
        | 2 => (P i).2
        | 3 => (P i).1 ^ 2
        | _ => (P i).2 ^ 2 := by
    simp [z, i.isLt]
  have hz_5 (t : Fin 5) : z 5 t = if (t : ℕ) = 3 then -1 else 0 := by
    simp [z]
  have hδ0 : (∑ i : Fin 5, δ i.castSucc) = 0 := by
    have h := hrel 0
    rw [Fin.sum_univ_castSucc] at h
    simpa [hz_cast, hz_5] using h
  have hδx : (∑ i : Fin 5, δ i.castSucc * (P i).1) = 0 := by
    have h := hrel 1
    rw [Fin.sum_univ_castSucc] at h
    simpa [hz_cast, hz_5] using h
  have hδy : (∑ i : Fin 5, δ i.castSucc * (P i).2) = 0 := by
    have h := hrel 2
    rw [Fin.sum_univ_castSucc] at h
    simpa [hz_cast, hz_5] using h
  have hδx2 : (∑ i : Fin 5, δ i.castSucc * (P i).1 ^ 2) = δ 5 := by
    have h := hrel 3
    rw [Fin.sum_univ_castSucc] at h
    have hlast : z (Fin.last 5) 3 = -1 := by simp [z, Fin.last]
    have hcast3 : ∀ i : Fin 5, z i.castSucc 3 = (P i).1 ^ 2 := fun i => by simp [hz_cast]
    rw [hlast] at h
    simp only [hcast3] at h
    change (∑ x : Fin 5, δ x.castSucc * (P x).1 ^ 2) + δ 5 * (-1) = 0 at h
    linarith
  have hδy2 : (∑ i : Fin 5, δ i.castSucc * (P i).2 ^ 2) = 0 := by
    have h := hrel 4
    rw [Fin.sum_univ_castSucc] at h
    simpa [hz_cast, hz_5] using h
  have hδ_nz : ∃ i : Fin 5, δ i.castSucc ≠ 0 := by
    by_contra hall0
    have hzero : ∀ i : Fin 5, δ i.castSucc = 0 := fun i =>
      Classical.not_not.mp fun h => hall0 ⟨i, h⟩
    have h5zero : δ 5 = 0 := by
      rw [← hδx2]
      simp [hzero]
    fin_cases sd
    · exact hsd (hzero 0)
    · exact hsd (hzero 1)
    · exact hsd (hzero 2)
    · exact hsd (hzero 3)
    · exact hsd (hzero 4)
    · exact hsd h5zero
  have hnorm :
      ∃ (γ : Fin 5 → ℝ) (lam : ℝ),
        0 ≤ lam ∧
        (∃ i : Fin 5, γ i ≠ 0) ∧
        (∑ i : Fin 5, γ i) = 0 ∧
        (∑ i : Fin 5, γ i * (P i).1) = 0 ∧
        (∑ i : Fin 5, γ i * (P i).2) = 0 ∧
        (∑ i : Fin 5, γ i * (P i).1 ^ 2) = lam ∧
        (∑ i : Fin 5, γ i * (P i).2 ^ 2) = 0 := by
    obtain ⟨i₀, hi₀⟩ := hδ_nz
    by_cases h5 : 0 ≤ δ 5
    · exact ⟨fun i => δ i.castSucc, δ 5, h5, ⟨i₀, hi₀⟩, hδ0, hδx, hδy, hδx2, hδy2⟩
    · refine ⟨fun i => -δ i.castSucc, -δ 5, by linarith, ⟨i₀, neg_ne_zero.mpr hi₀⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [Finset.sum_neg_distrib, hδ0]
      · simp [neg_mul, Finset.sum_neg_distrib, hδx]
      · simp [neg_mul, Finset.sum_neg_distrib, hδy]
      · simp [neg_mul, Finset.sum_neg_distrib, hδx2]
      · simp [neg_mul, Finset.sum_neg_distrib, hδy2]
  obtain ⟨γ, lam, hlam, ⟨sγ, hsγ⟩, hγ0, hγx, hγy, hγx2, hγy2⟩ := hnorm
  let π : Equiv.Perm (Fin 5) := Tuple.sort γ
  have hmono : Monotone (γ ∘ π) := Tuple.monotone_sort γ
  have hg_sum : (∑ m : Fin 5, γ (π m)) = 0 := by rw [Equiv.sum_comp π γ, hγ0]
  have hg01 : γ (π 0) ≤ γ (π 1) := hmono (by decide : (0 : Fin 5) ≤ 1)
  have hg12 : γ (π 1) ≤ γ (π 2) := hmono (by decide : (1 : Fin 5) ≤ 2)
  have hg23 : γ (π 2) ≤ γ (π 3) := hmono (by decide : (2 : Fin 5) ≤ 3)
  have hg34 : γ (π 3) ≤ γ (π 4) := hmono (by decide : (3 : Fin 5) ≤ 4)
  have hg_nz : γ (π (π.symm sγ)) ≠ 0 := by simpa using hsγ
  have hg4_pos : 0 < γ (π 4) := by
    by_contra hle
    have h4 : γ (π 4) ≤ 0 := not_lt.mp hle
    rw [Fin.sum_univ_five] at hg_sum
    generalize π.symm sγ = m at hg_nz
    fin_cases m <;> dsimp at hg_nz <;>
      (have : γ (π _) < 0 := lt_of_le_of_ne (by linarith) hg_nz; linarith)
  by_cases hg1 : γ (π 1) ≤ 0
  · -- At most 3 positive entries: pick the exact nonnegative subset `S` (`|S| ≤ 3`)
    have hexS :
        ∃ S : Finset (Fin 5),
          S.card ≤ 3 ∧ π 4 ∈ S ∧
          (∀ m : Fin 5, π m ∈ S → 0 ≤ γ (π m)) ∧
          (∀ m : Fin 5, π m ∉ S → γ (π m) ≤ 0) := by
      have hmem_iff (m : Fin 5) (A : Finset (Fin 5)) :
          π m ∈ A.map π.toEmbedding ↔ m ∈ A := by simp
      by_cases hg2 : 0 ≤ γ (π 2)
      · let A : Finset (Fin 5) := {2, 3, 4}
        refine ⟨A.map π.toEmbedding, by rw [Finset.card_map]; decide, by simp [A], ?_, ?_⟩
        · intro m hm; rw [hmem_iff] at hm
          fin_cases m <;> dsimp at * <;> simp [A] at hm
          all_goals linarith
        · intro m hm; rw [hmem_iff] at hm
          fin_cases m <;> dsimp at * <;> simp [A] at hm
          all_goals linarith
      · by_cases hg3 : 0 ≤ γ (π 3)
        · let A : Finset (Fin 5) := {3, 4}
          refine ⟨A.map π.toEmbedding, by rw [Finset.card_map]; decide, by simp [A], ?_, ?_⟩
          · intro m hm; rw [hmem_iff] at hm
            fin_cases m <;> dsimp at * <;> simp [A] at hm
            all_goals linarith
          · intro m hm; rw [hmem_iff] at hm
            fin_cases m <;> dsimp at * <;> simp [A] at hm
            all_goals linarith
        · let A : Finset (Fin 5) := {4}
          refine ⟨A.map π.toEmbedding, by rw [Finset.card_map]; decide, by simp [A], ?_, ?_⟩
          · intro m hm; rw [hmem_iff] at hm
            fin_cases m <;> dsimp at * <;> simp [A] at hm
            linarith
          · intro m hm; rw [hmem_iff] at hm
            fin_cases m <;> dsimp at * <;> simp [A] at hm
            all_goals linarith
    obtain ⟨S, hScard, h4inS, hSin, hSout⟩ := hexS
    obtain ⟨cx, cy, a2, b2, ha2, hb2, hiff⟩ := hreal S hScard
    let LE : Fin 5 → ℝ := fun i =>
      (((P i).1 - cx) ^ 2 * b2 + ((P i).2 - cy) ^ 2 * a2) - a2 * b2
    have hLE_sum : (∑ m : Fin 5, γ (π m) * LE (π m)) = b2 * lam := by
      rw [Equiv.sum_comp π (fun i => γ i * LE i)]
      have hlin : (∑ i : Fin 5, γ i * LE i) =
          b2 * (∑ i : Fin 5, γ i * (P i).1 ^ 2) +
            a2 * (∑ i : Fin 5, γ i * (P i).2 ^ 2) -
            (2 * cx * b2) * (∑ i : Fin 5, γ i * (P i).1) -
            (2 * cy * a2) * (∑ i : Fin 5, γ i * (P i).2) +
            (cx ^ 2 * b2 + cy ^ 2 * a2 - a2 * b2) * (∑ i : Fin 5, γ i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [LE]
        ring
      rw [hlin, hγx2, hγy2, hγx, hγy, hγ0]
      ring
    have hm_le : ∀ m : Fin 5, γ (π m) * LE (π m) ≤ 0 := by
      intro m
      by_cases hm : π m ∈ S
      · have hlt : LE (π m) < 0 := sub_neg.mpr ((hiff (π m)).mpr hm)
        exact mul_nonpos_of_nonneg_of_nonpos (hSin m hm) (le_of_lt hlt)
      · have hnot : ¬ (((P (π m)).1 - cx) ^ 2 * b2 + ((P (π m)).2 - cy) ^ 2 * a2 < a2 * b2) :=
          fun h => hm ((hiff (π m)).mp h)
        have hge : 0 ≤ LE (π m) := sub_nonneg.mpr (not_lt.mp hnot)
        exact mul_nonpos_of_nonpos_of_nonneg (hSout m hm) hge
    have hm4_lt : γ (π 4) * LE (π 4) < 0 :=
      mul_neg_of_pos_of_neg hg4_pos (sub_neg.mpr ((hiff (π 4)).mpr h4inS))
    have h0 := hm_le 0; have h1 := hm_le 1; have h2 := hm_le 2; have h3 := hm_le 3
    have hb2lam : 0 ≤ b2 * lam := mul_nonneg (le_of_lt hb2) hlam
    rw [Fin.sum_univ_five] at hLE_sum
    linarith
  · -- `0 < γ (π 1)`: four strictly positive weights force all 5 points onto a horizontal line!
    have hg1_pos : 0 < γ (π 1) := not_le.mp hg1
    have hg2_pos : 0 < γ (π 2) := lt_of_lt_of_le hg1_pos hg12
    have hg3_pos : 0 < γ (π 3) := lt_of_lt_of_le hg2_pos hg23
    let y₀ : ℝ := (P (π 0)).2
    have hy_sum : (∑ m : Fin 5, γ (π m) * ((P (π m)).2 - y₀) ^ 2) = 0 := by
      rw [Equiv.sum_comp π (fun i => γ i * ((P i).2 - y₀) ^ 2)]
      have hlin : (∑ i : Fin 5, γ i * ((P i).2 - y₀) ^ 2) =
          (∑ i : Fin 5, γ i * (P i).2 ^ 2) -
            (2 * y₀) * (∑ i : Fin 5, γ i * (P i).2) +
            y₀ ^ 2 * (∑ i : Fin 5, γ i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hlin, hγy2, hγy, hγ0]
      ring
    rw [Fin.sum_univ_five] at hy_sum
    have ht0 : γ (π 0) * ((P (π 0)).2 - y₀) ^ 2 = 0 := by dsimp [y₀]; ring
    have ht1 : 0 ≤ γ (π 1) * ((P (π 1)).2 - y₀) ^ 2 :=
      mul_nonneg (le_of_lt hg1_pos) (sq_nonneg _)
    have ht2 : 0 ≤ γ (π 2) * ((P (π 2)).2 - y₀) ^ 2 :=
      mul_nonneg (le_of_lt hg2_pos) (sq_nonneg _)
    have ht3 : 0 ≤ γ (π 3) * ((P (π 3)).2 - y₀) ^ 2 :=
      mul_nonneg (le_of_lt hg3_pos) (sq_nonneg _)
    have ht4 : 0 ≤ γ (π 4) * ((P (π 4)).2 - y₀) ^ 2 :=
      mul_nonneg (le_of_lt hg4_pos) (sq_nonneg _)
    have hy_all : ∀ i : Fin 5, (P i).2 = y₀ := by
      intro i
      rw [← π.apply_symm_apply i]
      generalize π.symm i = m
      fin_cases m
      · rfl
      · dsimp; have hz1 : γ (π 1) * ((P (π 1)).2 - y₀) ^ 2 = 0 := by linarith
        have hsq : ((P (π 1)).2 - y₀) ^ 2 = 0 :=
          (mul_eq_zero.mp hz1).resolve_left (ne_of_gt hg1_pos)
        linarith [sq_eq_zero_iff.mp hsq]
      · dsimp; have hz2 : γ (π 2) * ((P (π 2)).2 - y₀) ^ 2 = 0 := by linarith
        have hsq : ((P (π 2)).2 - y₀) ^ 2 = 0 :=
          (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hg2_pos)
        linarith [sq_eq_zero_iff.mp hsq]
      · dsimp; have hz3 : γ (π 3) * ((P (π 3)).2 - y₀) ^ 2 = 0 := by linarith
        have hsq : ((P (π 3)).2 - y₀) ^ 2 = 0 :=
          (mul_eq_zero.mp hz3).resolve_left (ne_of_gt hg3_pos)
        linarith [sq_eq_zero_iff.mp hsq]
      · dsimp; have hz4 : γ (π 4) * ((P (π 4)).2 - y₀) ^ 2 = 0 := by linarith
        have hsq : ((P (π 4)).2 - y₀) ^ 2 = 0 :=
          (mul_eq_zero.mp hz4).resolve_left (ne_of_gt hg4_pos)
        linarith [sq_eq_zero_iff.mp hsq]
    have hinjX : Function.Injective (fun i : Fin 5 => (P i).1) := by
      intro i j hEq
      exact hinjP (Prod.ext hEq (by rw [hy_all i, hy_all j]))
    let σ : Equiv.Perm (Fin 5) := Tuple.sort (fun i : Fin 5 => (P i).1)
    have hmonoX : Monotone ((fun i : Fin 5 => (P i).1) ∘ σ) := Tuple.monotone_sort _
    have hx01 : (P (σ 0)).1 < (P (σ 1)).1 :=
      lt_of_le_of_ne (hmonoX (by decide : (0 : Fin 5) ≤ 1))
        (fun h => (by decide : (0 : Fin 5) ≠ 1) (σ.injective (hinjX h)))
    have hx12 : (P (σ 1)).1 < (P (σ 2)).1 :=
      lt_of_le_of_ne (hmonoX (by decide : (1 : Fin 5) ≤ 2))
        (fun h => (by decide : (1 : Fin 5) ≠ 2) (σ.injective (hinjX h)))
    let Salt : Finset (Fin 5) := ({0, 2} : Finset (Fin 5)).map σ.toEmbedding
    obtain ⟨cx, cy, a2, b2, _, hb2, hiff⟩ :=
      hreal Salt (by dsimp [Salt]; rw [Finset.card_map]; decide)
    have hin0 : ((P (σ 0)).1 - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2 < a2 * b2 := by
      rw [← hy_all (σ 0)]
      exact (hiff (σ 0)).mpr (by simp [Salt])
    have hin2 : ((P (σ 2)).1 - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2 < a2 * b2 := by
      rw [← hy_all (σ 2)]
      exact (hiff (σ 2)).mpr (by simp [Salt])
    have hout1 : a2 * b2 ≤ ((P (σ 1)).1 - cx) ^ 2 * b2 + (y₀ - cy) ^ 2 * a2 := by
      rw [← hy_all (σ 1)]
      apply not_lt.mp
      intro h1
      have hm := (hiff (σ 1)).mp h1
      simp [Salt] at hm
    exact horizontal_alternating_impossible hb2 hx01 hx12 hin0 hin2 hout1

/-- Tier 3 universal impossibility (`n* = 5`): no `5` points in `ℝ³` can be shattered into all
`32` subsets by `3D` open balls `ℬ₃` (`VCdim(ℬ₃) ≤ 4`). -/
theorem tier3_balls3d_no_shatter_5 (P : Fin 5 → ℝ × ℝ × ℝ) :
    ¬ ∀ S : Finset (Fin 5),
      ∃ (c : ℝ × ℝ × ℝ) (R2 : ℝ),
        ∀ i : Fin 5, sqDist3 (P i) c < R2 ↔ i ∈ S := by
  intro hshat
  obtain ⟨γ, ⟨s₀, hs₀⟩, hsum, hx, hy, hz⟩ :=
    HuaKongLean.Core.Geometry.radon_affine_dependence_R3 P
  let _ : DecidablePred (fun i : Fin 5 => 0 < γ i) := Classical.decPred _
  let S₁ : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => 0 < γ i)
  let S₂ : Finset (Fin 5) := Finset.univ \ S₁
  obtain ⟨c₁, R₁, hc₁⟩ := hshat S₁
  obtain ⟨c₂, R₂, hc₂⟩ := hshat S₂
  let Δ : Fin 5 → ℝ := fun i => (R₁ - sqDist3 (P i) c₁) - (R₂ - sqDist3 (P i) c₂)
  have hΔ_sum : (∑ i : Fin 5, γ i * Δ i) = 0 := by
    have hlin : (∑ i : Fin 5, γ i * Δ i) =
        2 * (c₁.1 - c₂.1) * (∑ i : Fin 5, γ i * (P i).1) +
          2 * (c₁.2.1 - c₂.2.1) * (∑ i : Fin 5, γ i * (P i).2.1) +
          2 * (c₁.2.2 - c₂.2.2) * (∑ i : Fin 5, γ i * (P i).2.2) +
          (R₁ - R₂ - sqDist3 c₁ (0, 0, 0) + sqDist3 c₂ (0, 0, 0)) * (∑ i : Fin 5, γ i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [Δ]
      unfold sqDist3
      ring
    rw [hlin, hx, hy, hz, hsum]
    ring
  have hterm_nonneg : ∀ i : Fin 5, 0 ≤ γ i * Δ i := by
    intro i
    by_cases hpos : 0 < γ i
    · have hi₁ : sqDist3 (P i) c₁ < R₁ := (hc₁ i).mpr (by simp [S₁, hpos])
      have hi₂ : ¬ (sqDist3 (P i) c₂ < R₂) := by
        intro h2; have hm := (hc₂ i).mp h2; simp [S₂, S₁, hpos] at hm
      exact le_of_lt (mul_pos hpos (by dsimp [Δ]; linarith [not_lt.mp hi₂]))
    · have hle : γ i ≤ 0 := not_lt.mp hpos
      have hi₁ : ¬ (sqDist3 (P i) c₁ < R₁) := by
        intro h1; have hm := (hc₁ i).mp h1; simp [S₁, hpos] at hm
      have hi₂ : sqDist3 (P i) c₂ < R₂ := (hc₂ i).mpr (by simp [S₂, S₁, hpos])
      exact mul_nonneg_of_nonpos_of_nonpos hle (le_of_lt (by dsimp [Δ]; linarith [not_lt.mp hi₁]))
  have hterm_pos : 0 < γ s₀ * Δ s₀ := by
    by_cases hpos : 0 < γ s₀
    · have hi₁ : sqDist3 (P s₀) c₁ < R₁ := (hc₁ s₀).mpr (by simp [S₁, hpos])
      have hi₂ : ¬ (sqDist3 (P s₀) c₂ < R₂) := by
        intro h2; have hm := (hc₂ s₀).mp h2; simp [S₂, S₁, hpos] at hm
      exact mul_pos hpos (by dsimp [Δ]; linarith [not_lt.mp hi₂])
    · have hlt : γ s₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs₀
      have hi₁ : ¬ (sqDist3 (P s₀) c₁ < R₁) := by
        intro h1; have hm := (hc₁ s₀).mp h1; simp [S₁, hpos] at hm
      have hi₂ : sqDist3 (P s₀) c₂ < R₂ := (hc₂ s₀).mpr (by simp [S₂, S₁, hpos])
      exact mul_pos_of_neg_of_neg hlt (by dsimp [Δ]; linarith [not_lt.mp hi₁])
  have h0 := hterm_nonneg 0; have h1 := hterm_nonneg 1; have h2 := hterm_nonneg 2
  have h3 := hterm_nonneg 3; have h4 := hterm_nonneg 4
  rw [Fin.sum_univ_five] at hΔ_sum
  fin_cases s₀ <;> (dsimp at hterm_pos; linarith)

/-- Tier 4 universal impossibility (`n* = 6`): no `6` unit vectors on `S³ ⊂ ℝ⁴` can realize all
`25` edges of `E_{25} = {S ⊆ Fin 6 : |S| = 2 ∨ (|S| = 3 ∧ 5 ∉ S)}` via spherical caps `𝒞(S³)`. -/
theorem tier4_caps_no_realize_e25 (u : Fin 6 → Fin 4 → ℝ)
    (hunit : ∀ k : Fin 6, (∑ d : Fin 4, (u k d) ^ 2) = 1) :
    ¬ ∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
      ∃ (w : Fin 4 → ℝ) (τ : ℝ),
        ∀ k : Fin 6, (τ < ∑ d : Fin 4, w d * u k d) ↔ k ∈ S := by
  intro hreal
  have hinj : Function.Injective u := by
    intro a b hEq
    by_contra hab
    have hrem : 0 < (Finset.univ \ ({a, b} : Finset (Fin 6))).card := by
      have hcard_ab : ({a, b} : Finset (Fin 6)).card = 2 := Finset.card_pair hab
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_ab]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem
    have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    obtain ⟨w, τ, hiff⟩ := hreal {a, c} (Or.inl (Finset.card_pair hca.symm))
    have ha : τ < ∑ d : Fin 4, w d * u a d := (hiff a).mpr (by simp)
    rw [hEq] at ha
    have hb : b ∈ ({a, c} : Finset (Fin 6)) := (hiff b).mp ha
    simp [ Ne.symm hab, Ne.symm hcb] at hb
  obtain ⟨γ, ⟨s₀, hs₀⟩, hsum, hcoord⟩ :=
    HuaKongLean.Core.Geometry.radon_affine_dependence 4 u
  let π : Equiv.Perm (Fin 6) := Tuple.sort γ
  have hmono : Monotone (γ ∘ π) := Tuple.monotone_sort γ
  have hg_sum : (∑ m : Fin 6, γ (π m)) = 0 := by rw [Equiv.sum_comp π γ, hsum]
  have hg01 : γ (π 0) ≤ γ (π 1) := hmono (by decide : (0 : Fin 6) ≤ 1)
  have hg12 : γ (π 1) ≤ γ (π 2) := hmono (by decide : (1 : Fin 6) ≤ 2)
  have hg23 : γ (π 2) ≤ γ (π 3) := hmono (by decide : (2 : Fin 6) ≤ 3)
  have hg34 : γ (π 3) ≤ γ (π 4) := hmono (by decide : (3 : Fin 6) ≤ 4)
  have hg45 : γ (π 4) ≤ γ (π 5) := hmono (by decide : (4 : Fin 6) ≤ 5)
  have hg_nz : γ (π (π.symm s₀)) ≠ 0 := by simpa using hs₀
  have hg5_pos : 0 < γ (π 5) := by
    by_contra hle
    have h5 : γ (π 5) ≤ 0 := not_lt.mp hle
    rw [Fin.sum_univ_six] at hg_sum
    generalize π.symm s₀ = m at hg_nz
    fin_cases m <;> dsimp at hg_nz <;>
      (have : γ (π _) < 0 := lt_of_le_of_ne (by linarith) hg_nz; linarith)
  have hg0_neg : γ (π 0) < 0 := by
    by_contra hge
    have h0 : 0 ≤ γ (π 0) := not_lt.mp hge
    rw [Fin.sum_univ_six] at hg_sum
    linarith
  -- Strict convexity of `S³`: `‖u_k - u_{π r}‖² > 0` for `k ≠ π r` rules out `1 + 5` splits
  have hnorm_diff_pos (a b : Fin 6) (hab : a ≠ b) :
      0 < ∑ d : Fin 4, (u a d - u b d) ^ 2 := by
    by_contra hle
    have hall : ∀ d : Fin 4, u a d = u b d := by
      have hsum4 := not_lt.mp hle
      rw [Fin.sum_univ_four] at hsum4
      have sq0 := sq_nonneg (u a 0 - u b 0)
      have sq1 := sq_nonneg (u a 1 - u b 1)
      have sq2 := sq_nonneg (u a 2 - u b 2)
      have sq3 := sq_nonneg (u a 3 - u b 3)
      intro d
      fin_cases d
      · dsimp; linarith [sq_eq_zero_iff.mp (by linarith : (u a 0 - u b 0) ^ 2 = 0)]
      · dsimp; linarith [sq_eq_zero_iff.mp (by linarith : (u a 1 - u b 1) ^ 2 = 0)]
      · dsimp; linarith [sq_eq_zero_iff.mp (by linarith : (u a 2 - u b 2) ^ 2 = 0)]
      · dsimp; linarith [sq_eq_zero_iff.mp (by linarith : (u a 3 - u b 3) ^ 2 = 0)]
    exact hab (hinj (funext hall))
  have hchord_zero (q : Fin 6) :
      (∑ m : Fin 6, γ (π m) * (∑ d : Fin 4, (u (π m) d - u q d) ^ 2)) = 0 := by
    rw [Equiv.sum_comp π (fun k => γ k * (∑ d : Fin 4, (u k d - u q d) ^ 2))]
    have hpt (k : Fin 6) :
        (∑ d : Fin 4, (u k d - u q d) ^ 2) = 2 - 2 * (∑ d : Fin 4, u q d * u k d) := by
      have hk := hunit k; have hq := hunit q
      have hring :
          (∑ d : Fin 4, (u k d - u q d) ^ 2) =
            (∑ d : Fin 4, (u k d) ^ 2) + (∑ d : Fin 4, (u q d) ^ 2) -
              2 * (∑ d : Fin 4, u q d * u k d) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hring, hk, hq]
      ring
    simp_rw [hpt]
    have hlin :
        (∑ k : Fin 6, γ k * (2 - 2 * ∑ d : Fin 4, u q d * u k d)) =
          2 * (∑ k : Fin 6, γ k) -
            2 * ∑ d : Fin 4, u q d * (∑ k : Fin 6, γ k * u k d) := by
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hlin, hsum]
    simp [hcoord]
  have hg1_neg : γ (π 1) < 0 := by
    by_contra hge
    have h1 : 0 ≤ γ (π 1) := not_lt.mp hge
    have hc0 := hchord_zero (π 0)
    rw [Fin.sum_univ_six] at hc0
    have ht0 : γ (π 0) * (∑ d : Fin 4, (u (π 0) d - u (π 0) d) ^ 2) = 0 := by simp
    have hnn (m : Fin 6) (hm : 0 ≤ γ (π m)) :
        0 ≤ γ (π m) * (∑ d : Fin 4, (u (π m) d - u (π 0) d) ^ 2) :=
      mul_nonneg hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht1 := hnn 1 h1
    have ht2 := hnn 2 (le_trans h1 hg12)
    have ht3 := hnn 3 (le_trans h1 (le_trans hg12 hg23))
    have ht4 := hnn 4 (le_trans h1 (le_trans hg12 (le_trans hg23 hg34)))
    have ht5 : 0 < γ (π 5) * (∑ d : Fin 4, (u (π 5) d - u (π 0) d) ^ 2) :=
      mul_pos hg5_pos (hnorm_diff_pos (π 5) (π 0) (π.injective.ne (by decide)))
    linarith
  have hg4_pos : 0 < γ (π 4) := by
    by_contra hle
    have h4 : γ (π 4) ≤ 0 := not_lt.mp hle
    have hc5 := hchord_zero (π 5)
    rw [Fin.sum_univ_six] at hc5
    have ht5 : γ (π 5) * (∑ d : Fin 4, (u (π 5) d - u (π 5) d) ^ 2) = 0 := by simp
    have hnp (m : Fin 6) (hm : γ (π m) ≤ 0) :
        γ (π m) * (∑ d : Fin 4, (u (π m) d - u (π 5) d) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht0 : γ (π 0) * (∑ d : Fin 4, (u (π 0) d - u (π 5) d) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hg0_neg (hnorm_diff_pos (π 0) (π 5) (π.injective.ne (by decide)))
    have ht1 := hnp 1 (le_of_lt hg1_neg)
    have ht2 := hnp 2 (le_trans hg23 (le_trans hg34 h4))
    have ht3 := hnp 3 (le_trans hg34 h4)
    have ht4 := hnp 4 h4
    linarith
  -- Helper ruling out any `S ∈ E_{25}` where `γ` has fixed opposite signs on `S` and `Sᶜ`
  have hcap_sum (w : Fin 4 → ℝ) (τ : ℝ) :
      (∑ m : Fin 6, γ (π m) * ((∑ d : Fin 4, w d * u (π m) d) - τ)) = 0 := by
    rw [Equiv.sum_comp π (fun k => γ k * ((∑ d : Fin 4, w d * u k d) - τ))]
    have hlin :
        (∑ k : Fin 6, γ k * ((∑ d : Fin 4, w d * u k d) - τ)) =
          (∑ d : Fin 4, w d * (∑ k : Fin 6, γ k * u k d)) - τ * (∑ k : Fin 6, γ k) := by
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hlin, hsum]
    simp [hcoord]
  have hmem_map (m : Fin 6) (A : Finset (Fin 6)) :
      π m ∈ A.map π.toEmbedding ↔ m ∈ A := by simp
  by_cases hg2 : 0 ≤ γ (π 2)
  · let A : Finset (Fin 6) := {0, 1}
    let S := A.map π.toEmbedding
    obtain ⟨w, τ, hiff⟩ := hreal S (Or.inl (by dsimp [S]; rw [Finset.card_map]; decide))
    have hcs := hcap_sum w τ
    rw [Fin.sum_univ_six] at hcs
    have h0 : γ (π 0) * ((∑ d : Fin 4, w d * u (π 0) d) - τ) < 0 :=
      mul_neg_of_neg_of_pos hg0_neg (sub_pos.mpr ((hiff (π 0)).mpr (by simp [S, A])))
    have h1 : γ (π 1) * ((∑ d : Fin 4, w d * u (π 1) d) - τ) < 0 :=
      mul_neg_of_neg_of_pos hg1_neg (sub_pos.mpr ((hiff (π 1)).mpr (by simp [S, A])))
    have hout (m : Fin 6) (hmA : m ∉ A) (hgm : 0 ≤ γ (π m)) :
        γ (π m) * ((∑ d : Fin 4, w d * u (π m) d) - τ) ≤ 0 := by
      have hnotS : π m ∉ S := by rw [hmem_map]; exact hmA
      have hle : (∑ d : Fin 4, w d * u (π m) d) ≤ τ :=
        not_lt.mp fun h => hnotS ((hiff (π m)).mp h)
      exact mul_nonpos_of_nonneg_of_nonpos hgm (sub_nonpos.mpr hle)
    have h2 := hout 2 (by decide) hg2
    have h3 := hout 3 (by decide) (le_trans hg2 hg23)
    have h4 := hout 4 (by decide) (le_of_lt hg4_pos)
    have h5 := hout 5 (by decide) (le_of_lt hg5_pos)
    linarith
  · by_cases hg3 : γ (π 3) ≤ 0
    · let A : Finset (Fin 6) := {4, 5}
      let S := A.map π.toEmbedding
      obtain ⟨w, τ, hiff⟩ := hreal S (Or.inl (by dsimp [S]; rw [Finset.card_map]; decide))
      have hcs := hcap_sum w τ
      rw [Fin.sum_univ_six] at hcs
      have h4 : 0 < γ (π 4) * ((∑ d : Fin 4, w d * u (π 4) d) - τ) :=
        mul_pos hg4_pos (sub_pos.mpr ((hiff (π 4)).mpr (by simp [S, A])))
      have h5 : 0 < γ (π 5) * ((∑ d : Fin 4, w d * u (π 5) d) - τ) :=
        mul_pos hg5_pos (sub_pos.mpr ((hiff (π 5)).mpr (by simp [S, A])))
      have hout (m : Fin 6) (hmA : m ∉ A) (hgm : γ (π m) ≤ 0) :
          0 ≤ γ (π m) * ((∑ d : Fin 4, w d * u (π m) d) - τ) := by
        have hnotS : π m ∉ S := by rw [hmem_map]; exact hmA
        have hle : (∑ d : Fin 4, w d * u (π m) d) ≤ τ :=
          not_lt.mp fun h => hnotS ((hiff (π m)).mp h)
        exact mul_nonneg_of_nonpos_of_nonpos hgm (sub_nonpos.mpr hle)
      have h0 := hout 0 (by decide) (le_of_lt hg0_neg)
      have h1 := hout 1 (by decide) (le_of_lt hg1_neg)
      have h2 := hout 2 (by decide) (le_of_lt (not_le.mp hg2))
      have h3 := hout 3 (by decide) hg3
      linarith
    · -- Balanced `3 + 3` split (`γ (π 2) < 0 < γ (π 3)`): whichever half misses `5` is in `E_{25}`
      have hg2_neg : γ (π 2) < 0 := not_le.mp hg2
      have hg3_pos : 0 < γ (π 3) := not_le.mp hg3
      let AV : Finset (Fin 6) := {0, 1, 2}
      let AU : Finset (Fin 6) := {3, 4, 5}
      let V := AV.map π.toEmbedding
      let U := AU.map π.toEmbedding
      by_cases h5V : (5 : Fin 6) ∈ V
      · have h5notU : (5 : Fin 6) ∉ U := by
          rw [← π.apply_symm_apply 5] at h5V ⊢
          rw [hmem_map] at h5V ⊢
          generalize π.symm 5 = m at h5V ⊢
          fin_cases m <;> simp [AV, AU] at h5V ⊢
        obtain ⟨w, τ, hiff⟩ :=
          hreal U (Or.inr ⟨by dsimp [U]; rw [Finset.card_map]; decide, h5notU⟩)
        have hcs := hcap_sum w τ
        rw [Fin.sum_univ_six] at hcs
        have h3 : 0 < γ (π 3) * ((∑ d : Fin 4, w d * u (π 3) d) - τ) :=
          mul_pos hg3_pos (sub_pos.mpr ((hiff (π 3)).mpr (by simp [U, AU])))
        have h4 : 0 < γ (π 4) * ((∑ d : Fin 4, w d * u (π 4) d) - τ) :=
          mul_pos hg4_pos (sub_pos.mpr ((hiff (π 4)).mpr (by simp [U, AU])))
        have h5 : 0 < γ (π 5) * ((∑ d : Fin 4, w d * u (π 5) d) - τ) :=
          mul_pos hg5_pos (sub_pos.mpr ((hiff (π 5)).mpr (by simp [U, AU])))
        have hout (m : Fin 6) (hmA : m ∉ AU) (hgm : γ (π m) ≤ 0) :
            0 ≤ γ (π m) * ((∑ d : Fin 4, w d * u (π m) d) - τ) := by
          have hnotS : π m ∉ U := by rw [hmem_map]; exact hmA
          have hle : (∑ d : Fin 4, w d * u (π m) d) ≤ τ :=
            not_lt.mp fun h => hnotS ((hiff (π m)).mp h)
          exact mul_nonneg_of_nonpos_of_nonpos hgm (sub_nonpos.mpr hle)
        have h0 := hout 0 (by decide) (le_of_lt hg0_neg)
        have h1 := hout 1 (by decide) (le_of_lt hg1_neg)
        have h2 := hout 2 (by decide) (le_of_lt hg2_neg)
        linarith
      · obtain ⟨w, τ, hiff⟩ :=
          hreal V (Or.inr ⟨by dsimp [V]; rw [Finset.card_map]; decide, h5V⟩)
        have hcs := hcap_sum w τ
        rw [Fin.sum_univ_six] at hcs
        have h0 : γ (π 0) * ((∑ d : Fin 4, w d * u (π 0) d) - τ) < 0 :=
          mul_neg_of_neg_of_pos hg0_neg (sub_pos.mpr ((hiff (π 0)).mpr (by simp [V, AV])))
        have h1 : γ (π 1) * ((∑ d : Fin 4, w d * u (π 1) d) - τ) < 0 :=
          mul_neg_of_neg_of_pos hg1_neg (sub_pos.mpr ((hiff (π 1)).mpr (by simp [V, AV])))
        have h2 : γ (π 2) * ((∑ d : Fin 4, w d * u (π 2) d) - τ) < 0 :=
          mul_neg_of_neg_of_pos hg2_neg (sub_pos.mpr ((hiff (π 2)).mpr (by simp [V, AV])))
        have hout (m : Fin 6) (hmA : m ∉ AV) (hgm : 0 ≤ γ (π m)) :
            γ (π m) * ((∑ d : Fin 4, w d * u (π m) d) - τ) ≤ 0 := by
          have hnotS : π m ∉ V := by rw [hmem_map]; exact hmA
          have hle : (∑ d : Fin 4, w d * u (π m) d) ≤ τ :=
            not_lt.mp fun h => hnotS ((hiff (π m)).mp h)
          exact mul_nonpos_of_nonneg_of_nonpos hgm (sub_nonpos.mpr hle)
        have h3 := hout 3 (by decide) (le_of_lt hg3_pos)
        have h4 := hout 4 (by decide) (le_of_lt hg4_pos)
        have h5 := hout 5 (by decide) (le_of_lt hg5_pos)
        linarith

/-- Theorem 1.3(3): complete two-sided four-tier minimal-vertex separation theorem (`Tiers 1–4`). -/
theorem four_tier_minimal_separations :
    (((11 : ℚ) / 10) / ((23 : ℚ) / 24) = 132 / 115 ∧
     (132 : ℚ) / 115 < 6 / 5 ∧
     ((1 : ℚ) / ((11 : ℚ) / 10)) ^ 2 + (0 / ((23 : ℚ) / 24)) ^ 2 = 100 / 121 ∧
     (100 : ℚ) / 121 < 1 ∧
     (0 / ((11 : ℚ) / 10)) ^ 2 + ((1 : ℚ) / ((23 : ℚ) / 24)) ^ 2 = 576 / 529 ∧
     (1 : ℚ) < 576 / 529 ∧
     (∀ P : Fin 4 → ℝ × ℝ,
       ¬ ∀ S : Finset (Fin 4),
         ∃ (c : ℝ × ℝ) (R2 : ℝ),
           ∀ i : Fin 4, ((P i).1 - c.1) ^ 2 + ((P i).2 - c.2) ^ 2 < R2 ↔ i ∈ S)) ∧
    ((Finset.univ.filter (fun S : Finset (Fin 5) => S.card ≤ 3)).card = 26 ∧
     1 + (5 + 1).choose 2 = 16 ∧
     16 < 26 ∧
     (∀ S : Finset (Fin 5), S.card ≤ 3 →
       ∃ (c : ℤ × ℤ × ℤ) (R2 : ℤ),
         0 < R2 ∧
         Finset.univ.filter (fun i : Fin 5 => sqDist3Z (tier2Points i) c < R2) = S) ∧
     (∀ P : Fin 5 → ℝ × ℝ,
       ¬ ∀ S : Finset (Fin 5), S.card ≤ 3 →
         ∃ (cx cy a2 b2 : ℝ),
           0 < a2 ∧ 0 < b2 ∧
           ∀ i : Fin 5,
             (((P i).1 - cx) ^ 2 * b2 + ((P i).2 - cy) ^ 2 * a2 < a2 * b2) ↔ i ∈ S)) ∧
    ((∀ i : Fin 5, (∑ d : Fin 4, (tier3VectorsS3 i d) ^ 2) = 1) ∧
     (Finset.univ : Finset (Finset (Fin 5))).card = 32 ∧
     (∀ S : Finset (Fin 5),
       ∃ (u : Fin 4 → ℚ) (τ : ℚ),
         Finset.univ.filter (fun i : Fin 5 => τ < ∑ d : Fin 4, u d * tier3VectorsS3 i d) = S) ∧
     (∀ P : Fin 5 → ℝ × ℝ × ℝ,
       ¬ ∀ S : Finset (Fin 5),
         ∃ (c : ℝ × ℝ × ℝ) (R2 : ℝ),
           ∀ i : Fin 5, sqDist3 (P i) c < R2 ↔ i ∈ S)) ∧
    ((Finset.univ.filter (fun S : Finset (Fin 6) =>
        S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S))).card = 25 ∧
     (∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
       ∃ L : Fin 5 → ℚ,
         Finset.univ.filter (fun k : Fin 6 => 0 < simplexCentroidEval L k) = S ∧
         ((5 : Fin 6) ∉ S → simplexCentroidEval L 5 ≤ -2 / 5) ∧
         ((5 : Fin 6) ∈ S → simplexCentroidEval L 5 = 1 / 5)) ∧
     (∀ u : Fin 6 → Fin 4 → ℝ,
       (∀ k : Fin 6, (∑ d : Fin 4, (u k d) ^ 2) = 1) →
       ¬ ∀ S : Finset (Fin 6), (S.card = 2 ∨ (S.card = 3 ∧ (5 : Fin 6) ∉ S)) →
         ∃ (w : Fin 4 → ℝ) (τ : ℝ),
           ∀ k : Fin 6, (τ < ∑ d : Fin 4, w d * u k d) ↔ k ∈ S)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    tier1_disks_no_shatter_4⟩, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, tier2_ellipses_no_realize_h5_le3⟩
    intro S hS
    exact ⟨(tier2BallWitness S).1, (tier2BallWitness S).2, tier2_all_dec S hS⟩
  · exact ⟨tier3_unit_and_shatter.1, tier3_unit_and_shatter.2.1, tier3_unit_and_shatter.2.2,
      tier3_balls3d_no_shatter_5⟩
  · exact ⟨tier4_e25_rat.1, tier4_e25_rat.2, tier4_caps_no_realize_e25⟩

/-- Explicit integer ball parameters `(D, (X, Y, Z), M)` realizing all 10 Table 4 `4`-tuples
over all `19` sample points of `P_{19,4} ⊂ ℤ³` (`‖D • p - (X, Y, Z)‖₂² < M`). -/
def table4BallWitness (k : Fin 10) : ℤ × (ℤ × ℤ × ℤ) × ℤ :=
  match (k : ℕ) with
  | 0 => (13360, ((-52431, -24970, 52336), 34629315877))
  | 1 => (258, ((-3116, 186, 6935), 55443779))
  | 2 => (10726, ((-673040, 642089, -41818), 881568624403))
  | 3 => (13292, ((120773, -196564, 114556), 75811674457))
  | 4 => (222, ((-1013, 424, 4959), 21575408))
  | 5 => (77364, ((-1800287, -6913457, 767187), 48848810224115))
  | 6 => (5940, ((5054, 57710, -152019), 32272600457))
  | 7 => (23670, ((3188934, 990489, 1941041), 11634555631108))
  | 8 => (50, ((1113, 70, -288), 1014063))
  | _ => (676, ((-526385, -115964, -535338), 566849488021))

private theorem table4_balls_full_intersection_dec :
    ∀ k : Fin 10,
      (table4MatchingP19_4 k).1.card = 4 ∧
      0 < (table4BallWitness k).1 ∧
      0 < (table4BallWitness k).2.2 ∧
      Finset.univ.filter (fun i : Fin 19 =>
        sqDist3Z (scalePt3Z (table4BallWitness k).1 (pointsP19_4 i))
          (table4BallWitness k).2.1 < (table4BallWitness k).2.2) =
        (table4MatchingP19_4 k).1 := by
  decide

private theorem table4_loads_and_p25_coplanar_dec :
    (∀ i : Fin 19,
      (∑ k : Fin 10,
        if i ∈ (table4MatchingP19_4 k).1 then (table4MatchingP19_4 k).2 else 0) = 4) ∧
    (∀ idx : Fin 25, idx ∈ ({4, 19, 20, 23} : Finset (Fin 25)) →
      -631 * (pointsP25_6 idx).1 - 964 * (pointsP25_6 idx).2.1 +
        835 * (pointsP25_6 idx).2.2 = 13040) := by
  decide

/-- Theorem 1.3(1): `P_{19,4}` Table 4 exact 10-ball full-sample intersections, regular fractional
matching `τ_LP = 19 / 4`, `P_{25,6}` coplanar quadruple, and strict integrality gap ladder. -/
theorem p19_4_matching_and_gap_ladder :
    (∀ k : Fin 10,
      (table4MatchingP19_4 k).1.card = 4 ∧
      ∃ (D : ℤ) (c : ℤ × ℤ × ℤ) (M : ℤ),
        0 < D ∧
        0 < M ∧
        Finset.univ.filter (fun i : Fin 19 =>
          sqDist3Z (scalePt3Z D (pointsP19_4 i)) c < M) = (table4MatchingP19_4 k).1) ∧
    (∀ i : Fin 19,
      (∑ k : Fin 10,
        if i ∈ (table4MatchingP19_4 k).1 then (table4MatchingP19_4 k).2 else 0) = 4) ∧
    (((∑ k : Fin 10, (table4MatchingP19_4 k).2 : ℕ) : ℚ) / 4 = 19 / 4) ∧
    (∀ idx : Fin 25, idx ∈ ({4, 19, 20, 23} : Finset (Fin 25)) →
      -631 * (pointsP25_6 idx).1 - 964 * (pointsP25_6 idx).2.1 +
        835 * (pointsP25_6 idx).2.2 = 13040) ∧
    ((2 : ℚ) < 40 / 19 ∧ (40 : ℚ) / 19 < 15 / 7 ∧ (15 : ℚ) / 7 < 54 / 25 ∧
     (54 : ℚ) / 25 = 216 / 100) := by
  refine ⟨?_, table4_loads_and_p25_coplanar_dec.1, ?_, table4_loads_and_p25_coplanar_dec.2,
    by norm_num⟩
  · intro k
    have hk := table4_balls_full_intersection_dec k
    exact ⟨hk.1, (table4BallWitness k).1, (table4BallWitness k).2.1,
      (table4BallWitness k).2.2, hk.2⟩
  · have hsum : (∑ k : Fin 10, (table4MatchingP19_4 k).2) = 19 := by decide
    rw [hsum]
    norm_num

/-- Combined proof of Pillar 3 (`SeparationsAndLadderSpec`). -/
theorem separations_and_ladder_proof : SeparationsAndLadderSpec :=
  ⟨tetrahedral_perturbation_and_potential_diff,
   four_tier_minimal_separations,
   p19_4_matching_and_gap_ladder⟩

/-! ### Phase 2B Breakthrough: Machine-Checked Resolution of Open Problem 7.3 (`H_9 = 6`) -/

/-- 36 explicit rational open balls `(D, (X, Y, Z), M)` (`D > 0, M > 0`) on `pointsP9_3_optimal`,
each cutting out an exact `3`-element full-sample trace over all `9` points and collectively
blocking every `5`-element subset `N ⊆ Fin 9` from piercing all `3`-point open balls. -/
def h9KillerBalls36 (k : Fin 36) : ℤ × (ℤ × ℤ × ℤ) × ℤ :=
  match (k : ℕ) with
  | 0  => (8, ((87, 62, 43), 14190))
  | 1  => (80, ((1159, 2464, -3132), 13580161))
  | 2  => (10, ((-6907, -422, 6125), 85670268))
  | 3  => (484, ((27107, 9561, -1720), 702307074))
  | 4  => (36, ((-25, 92, -240), 200537))
  | 5  => (42, ((-5212, 2983, 23327), 576383400))
  | 6  => (50, ((691, -846, -799), 1403248))
  | 7  => (200, ((-36867, -9594, 17805), 1795573750))
  | 8  => (50, ((-32592, -8008, 14739), 1347927899))
  | 9  => (106, ((1739, 964, -150), 3994679))
  | 10 => (126, ((-18179, -5328, 8306), 436000547))
  | 11 => (14, ((343, 37, -288), 193576))
  | 12 => (202, ((68386, 26750, -43833), 7235383767))
  | 13 => (152, ((-914, -937, 895), 9647142))
  | 14 => (346, ((2233, -5136, -860), 14790199))
  | 15 => (42, ((-5183, 2960, 23167), 568537968))
  | 16 => (42, ((-5263, 3022, 23591), 589487016))
  | 17 => (140, ((2115, 1177, -197), 6178483))
  | 18 => (58, ((1839, 3247, -4834), 33406312))
  | 19 => (22, ((789, 126, -580), 936231))
  | 20 => (96, ((-1199, -6341, -453), 37268627))
  | 21 => (20, ((2047, -844, -3611), 17752626))
  | 22 => (238, ((5775, 610, -4855), 54949212))
  | 23 => (14, ((-9723, -594, 8620), 169725783))
  | 24 => (28, ((-10, 73, -209), 130086))
  | 25 => (42, ((-5224, 2986, 23357), 577923531))
  | 26 => (50, ((14738, 1412, -8072), 280896022))
  | 27 => (98, ((-1484, -1346, 414), 6044134))
  | 28 => (38, ((-23680, -6444, 11828), 745185522))
  | 29 => (4, ((-2621, -644, 1185), 8716402))
  | 30 => (50, ((-264, 158, 614), 647206))
  | 31 => (512, ((7387, 4300, 27), 76427458))
  | 32 => (116, ((3717, 6556, -9762), 136380277))
  | 33 => (228, ((-2767, 923, 9369), 97258571))
  | 34 => (6, ((-746, 428, 3343), 11836887))
  | _  => (48, ((-595, -3145, -225), 9162587))

/-- Exact 3-element traces `(i₀, i₁, i₂)` realized by `h9KillerBalls36` on `P*_{9,3}`. -/
def h9KillerTriples36 (k : Fin 36) : Fin 9 × Fin 9 × Fin 9 :=
  match (k : ℕ) with
  | 0  => (0, 5, 7)
  | 1  => (0, 6, 8)
  | 2  => (3, 5, 6)
  | 3  => (0, 1, 3)
  | 4  => (1, 2, 5)
  | 5  => (3, 4, 7)
  | 6  => (1, 4, 8)
  | 7  => (2, 4, 6)
  | 8  => (2, 3, 8)
  | 9  => (0, 2, 7)
  | 10 => (4, 5, 8)
  | 11 => (1, 7, 8)
  | 12 => (0, 1, 6)
  | 13 => (2, 5, 7)
  | 14 => (1, 4, 5)
  | 15 => (3, 6, 7)
  | 16 => (0, 3, 4)
  | 17 => (0, 2, 5)
  | 18 => (2, 6, 8)
  | 19 => (1, 2, 7)
  | 20 => (4, 7, 8)
  | 21 => (1, 5, 8)
  | 22 => (1, 5, 7)
  | 23 => (2, 3, 6)
  | 24 => (0, 1, 2)
  | 25 => (3, 4, 6)
  | 26 => (1, 4, 7)
  | 27 => (5, 7, 8)
  | 28 => (2, 3, 4)
  | 29 => (2, 4, 8)
  | 30 => (0, 5, 6)
  | 31 => (0, 6, 7)
  | 32 => (1, 6, 8)
  | 33 => (0, 3, 5)
  | 34 => (0, 3, 7)
  | _  => (4, 5, 7)

theorem h9_balls_and_quad_cover_dec :
    (∀ i j : Fin 9, pointsP9_3_optimal i = pointsP9_3_optimal j → i = j) ∧
    (∀ k : Fin 36,
      0 < (h9KillerBalls36 k).1 ∧
      0 < (h9KillerBalls36 k).2.2 ∧
      (h9KillerTriples36 k).1 < (h9KillerTriples36 k).2.1 ∧
      (h9KillerTriples36 k).2.1 < (h9KillerTriples36 k).2.2 ∧
      (∀ i : Fin 9,
        (sqDist3Z (scalePt3Z (h9KillerBalls36 k).1 (pointsP9_3_optimal i))
          (h9KillerBalls36 k).2.1 < (h9KillerBalls36 k).2.2) ↔
        (i = (h9KillerTriples36 k).1 ∨ i = (h9KillerTriples36 k).2.1 ∨
         i = (h9KillerTriples36 k).2.2))) ∧
    (∀ a b c d : Fin 9, a < b → b < c → c < d →
      ∃ k ∈ (Finset.univ : Finset (Fin 36)),
        ((h9KillerTriples36 k).1 = a ∨ (h9KillerTriples36 k).1 = b ∨
         (h9KillerTriples36 k).1 = c ∨ (h9KillerTriples36 k).1 = d) ∧
        ((h9KillerTriples36 k).2.1 = a ∨ (h9KillerTriples36 k).2.1 = b ∨
         (h9KillerTriples36 k).2.1 = c ∨ (h9KillerTriples36 k).2.1 = d) ∧
        ((h9KillerTriples36 k).2.2 = a ∨ (h9KillerTriples36 k).2.2 = b ∨
         (h9KillerTriples36 k).2.2 = c ∨ (h9KillerTriples36 k).2.2 = d)) := by
  decide

/-- **Open Problem 7.3 Resolution (`H_9 ≥ 6`, hence `H_9 = 6` with Theorem 1.3(2)'s `H_9 ≤ 6`)**:
Every one of the 36 balls in `h9KillerBalls36` has positive denominator `D > 0`, positive squared
radius `M > 0`, and cuts out an exact `3`-point full-sample trace on `pointsP9_3_optimal`; and
every strictly ordered `4`-tuple `a < b < c < d` in `Fin 9` contains at least one of these 36
realized `3`-point open-ball traces (eliminating all `3`-ball-free `4`-element independent sets). -/
theorem exact_H9_lower_bound_six :
    Function.Injective pointsP9_3_optimal ∧
    (∀ k : Fin 36,
      0 < (h9KillerBalls36 k).1 ∧
      0 < (h9KillerBalls36 k).2.2 ∧
      (Finset.univ.filter (fun i : Fin 9 =>
        sqDist3Z (scalePt3Z (h9KillerBalls36 k).1 (pointsP9_3_optimal i))
          (h9KillerBalls36 k).2.1 < (h9KillerBalls36 k).2.2)).card = 3) ∧
    (∀ a b c d : Fin 9, a < b → b < c → c < d →
      ∃ k : Fin 36,
        ∀ i : Fin 9,
          i ∈ Finset.univ.filter (fun j : Fin 9 =>
            sqDist3Z (scalePt3Z (h9KillerBalls36 k).1 (pointsP9_3_optimal j))
              (h9KillerBalls36 k).2.1 < (h9KillerBalls36 k).2.2) →
          (i = a ∨ i = b ∨ i = c ∨ i = d)) := by
  refine ⟨h9_balls_and_quad_cover_dec.1, ?_, ?_⟩
  · intro k
    have hk := h9_balls_and_quad_cover_dec.2.1 k
    refine ⟨hk.1, hk.2.1, ?_⟩
    let t := h9KillerTriples36 k
    have hset :
        Finset.univ.filter (fun i : Fin 9 =>
          sqDist3Z (scalePt3Z (h9KillerBalls36 k).1 (pointsP9_3_optimal i))
            (h9KillerBalls36 k).2.1 < (h9KillerBalls36 k).2.2) =
        ({t.1, t.2.1, t.2.2} : Finset (Fin 9)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hk.2.2.2.2 i
    rw [hset]
    have h12 : t.1 ≠ t.2.1 := ne_of_lt hk.2.2.1
    have h23 : t.2.1 ≠ t.2.2 := ne_of_lt hk.2.2.2.1
    have h13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans hk.2.2.1 hk.2.2.2.1)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · intro a b c d hab hbc hcd
    obtain ⟨k, _, h1, h2, h3⟩ := h9_balls_and_quad_cover_dec.2.2 a b c d hab hbc hcd
    refine ⟨k, ?_⟩
    intro i hi
    have hmem := (h9_balls_and_quad_cover_dec.2.1 k).2.2.2.2 i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hmem.mp hi with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

end HuaKongLean.Campaigns.Ball3DEpsNet
