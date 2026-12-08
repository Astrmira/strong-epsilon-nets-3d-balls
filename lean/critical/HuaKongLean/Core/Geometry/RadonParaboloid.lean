/-
Copyright (c) 2026 HuaKongLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HuaKongLean
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Division-Free Linear Dependence, Paraboloid Two-Ball Exclusion, and Balanced `3 + 3` Radon Nets

Reusable discrete-geometry infrastructure in `HuaKongLean.Core.Geometry`:

1. **`exists_nontrivial_linear_relation` & `radon_affine_dependence`**: Division-free Fundamental
   Lemma of Linear Algebra (`d + 1` vectors in `ℝ^d` admit a nontrivial linear relation) and
   homogeneous Radon affine dependence (`d + 2` points in `ℝ^d` admit a zero-sum nontrivial affine
   relation).
2. **`two_ball_potential_diff` & `signed_affine_two_ball_exclusion`**: Subtracting two Euclidean
   open-ball potentials cancels `‖x‖₂²` into an affine functional; consequently, no `3 + 3` balanced
   Radon partition of `6` points in `ℝ³` can have both `3`-element halves strictly separated from
   each other by open balls.
3. **`exists_balanced_radon_R3` & `universal_three_ball_net_le_sub_three`**: Every `6`-point family
   in `ℝ³` admits a balanced `3 + 3` signed affine relation (unifying degenerate `5`-point and
   generic `6`-point configurations via `Tuple.sort` and a single ratio elimination), yielding a
   `3`-element hitting net at `N = 6` (`H_6 ≤ 3`) and an `(N - 3)`-element hitting net for all
   continuous open balls containing `≥ 3` points across every `N ≥ 6` (`H_N ≤ N - 3`).
-/

@[expose] public section

namespace HuaKongLean.Core.Geometry

/-- Squared Euclidean distance between two points in `ℝ³`. -/
def sqDistR3 (p c : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - c.1) ^ 2 + (p.2.1 - c.2.1) ^ 2 + (p.2.2 - c.2.2) ^ 2

/-- Subtracting two open-ball potentials `(R_U² - ‖x - c_U‖₂²) - (R_V² - ‖x - c_V‖₂²)` cancels
`‖x‖₂²` and yields an affine functional on `ℝ³`. -/
theorem two_ball_potential_diff (x cU cV : ℝ × ℝ × ℝ) (RU2 RV2 : ℝ) :
    (RU2 - sqDistR3 x cU) - (RV2 - sqDistR3 x cV) =
      2 * ((cU.1 - cV.1) * x.1 + (cU.2.1 - cV.2.1) * x.2.1 + (cU.2.2 - cV.2.2) * x.2.2) +
        (RU2 - RV2 - sqDistR3 cU (0, 0, 0) + sqDistR3 cV (0, 0, 0)) := by
  unfold sqDistR3
  ring

/-- Division-free Fundamental Lemma of Linear Algebra over `ℝ`: any `d + 1` vectors in `Fin d → ℝ`
admit a nontrivial `ℝ`-linear relation. -/
theorem exists_nontrivial_linear_relation :
    ∀ (d : ℕ) (z : Fin (d + 1) → Fin d → ℝ),
      ∃ γ : Fin (d + 1) → ℝ,
        (∃ s : Fin (d + 1), γ s ≠ 0) ∧
        ∀ t : Fin d, (∑ s : Fin (d + 1), γ s * z s t) = 0
  | 0, _ =>
    ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun t => Fin.elim0 t⟩
  | d + 1, z => by
    by_cases hall : ∀ s : Fin (d + 2), z s (Fin.last d) = 0
    · obtain ⟨γ', ⟨s₀, hs₀⟩, hsum'⟩ :=
        exists_nontrivial_linear_relation d (fun (i : Fin (d + 1)) (t : Fin d) =>
          z i.castSucc t.castSucc)
      let γ : Fin (d + 2) → ℝ := Fin.snoc γ' 0
      refine ⟨γ, ⟨s₀.castSucc, ?_⟩, ?_⟩
      · simp [γ, hs₀]
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · simp [hall]
        · intro t₀
          rw [Fin.sum_univ_castSucc]
          simp [γ, hsum' t₀]
    · have hex : ∃ piv : Fin (d + 2), z piv (Fin.last d) ≠ 0 := by
        by_contra hnone
        apply hall
        intro s
        by_contra hs
        exact hnone ⟨s, hs⟩
      obtain ⟨piv, hpiv⟩ := hex
      let z' : Fin (d + 1) → Fin d → ℝ := fun i t =>
        z piv (Fin.last d) * z (piv.succAbove i) t.castSucc -
          z (piv.succAbove i) (Fin.last d) * z piv t.castSucc
      obtain ⟨γ', ⟨i₀, hi₀⟩, hsum'⟩ := exists_nontrivial_linear_relation d z'
      let c_piv : ℝ := -(∑ i : Fin (d + 1), γ' i * z (piv.succAbove i) (Fin.last d))
      let γ : Fin (d + 2) → ℝ := piv.insertNth c_piv (fun i => γ' i * z piv (Fin.last d))
      refine ⟨γ, ⟨piv.succAbove i₀, ?_⟩, ?_⟩
      · simp [γ, mul_ne_zero hi₀ hpiv]
      · intro t
        rw [Fin.sum_univ_succAbove _ piv]
        simp only [γ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        refine Fin.lastCases ?_ ?_ t
        · dsimp [c_piv]
          have hpull :
              (∑ i : Fin (d + 1),
                  γ' i * z piv (Fin.last d) * z (piv.succAbove i) (Fin.last d)) =
                (∑ i : Fin (d + 1), γ' i * z (piv.succAbove i) (Fin.last d)) *
                  z piv (Fin.last d) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hpull]
          ring
        · intro t₀
          have hlin := hsum' t₀
          dsimp [z'] at hlin
          have hrew :
              c_piv * z piv t₀.castSucc +
                  (∑ i : Fin (d + 1),
                    γ' i * z piv (Fin.last d) * z (piv.succAbove i) t₀.castSucc) =
                ∑ i : Fin (d + 1),
                  γ' i *
                    (z piv (Fin.last d) * z (piv.succAbove i) t₀.castSucc -
                      z (piv.succAbove i) (Fin.last d) * z piv t₀.castSucc) := by
            dsimp [c_piv]
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hrew, hlin]

/-- Homogeneous Radon affine dependence in `ℝ^d`: any `d + 2` points admit a nontrivial zero-sum
affine dependence. -/
theorem radon_affine_dependence (d : ℕ) (p : Fin (d + 2) → Fin d → ℝ) :
    ∃ γ : Fin (d + 2) → ℝ,
      (∃ s : Fin (d + 2), γ s ≠ 0) ∧
      (∑ s : Fin (d + 2), γ s) = 0 ∧
      ∀ t : Fin d, (∑ s : Fin (d + 2), γ s * p s t) = 0 := by
  let z : Fin (d + 2) → Fin (d + 1) → ℝ := fun s => Fin.snoc (p s) 1
  obtain ⟨γ, hnz, hsum⟩ := exists_nontrivial_linear_relation (d + 1) z
  refine ⟨γ, hnz, ?_, ?_⟩
  · have hlast := hsum (Fin.last d)
    simpa [z] using hlast
  · intro t
    have ht := hsum t.castSucc
    simpa [z] using ht

/-- Homogeneous Radon affine dependence specialized to `5` points in `ℝ × ℝ × ℝ`. -/
theorem radon_affine_dependence_R3 (p : Fin 5 → ℝ × ℝ × ℝ) :
    ∃ γ : Fin 5 → ℝ,
      (∃ s : Fin 5, γ s ≠ 0) ∧
      (∑ s : Fin 5, γ s) = 0 ∧
      (∑ s : Fin 5, γ s * (p s).1) = 0 ∧
      (∑ s : Fin 5, γ s * (p s).2.1) = 0 ∧
      (∑ s : Fin 5, γ s * (p s).2.2) = 0 := by
  let pv : Fin 5 → Fin 3 → ℝ := fun s t =>
    match (t : ℕ) with
    | 0 => (p s).1
    | 1 => (p s).2.1
    | _ => (p s).2.2
  obtain ⟨γ, hnz, h0, hcoord⟩ := radon_affine_dependence 3 pv
  exact ⟨γ, hnz, h0, hcoord 0, hcoord 1, hcoord 2⟩

private def liftCastSuccPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp

private def revPerm6 : Equiv.Perm (Fin 6) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- **Balanced `3 + 3` Signed Radon Relation in `ℝ³` (Lemma 5.2)**:
Every `6` points `p : Fin 6 → ℝ × ℝ × ℝ` admit a nontrivial zero-sum affine relation `γ` and a
permutation `π : Equiv.Perm (Fin 6)` such that `γ` is nonpositive on `{π 0, π 1, π 2}` and
nonnegative on `{π 3, π 4, π 5}`. -/
theorem exists_balanced_radon_R3 (p : Fin 6 → ℝ × ℝ × ℝ) :
    ∃ (γ : Fin 6 → ℝ) (π : Equiv.Perm (Fin 6)),
      (∃ s : Fin 6, γ s ≠ 0) ∧
      (∑ s : Fin 6, γ s) = 0 ∧
      (∑ s : Fin 6, γ s * (p s).1) = 0 ∧
      (∑ s : Fin 6, γ s * (p s).2.1) = 0 ∧
      (∑ s : Fin 6, γ s * (p s).2.2) = 0 ∧
      γ (π 0) ≤ 0 ∧ γ (π 1) ≤ 0 ∧ γ (π 2) ≤ 0 ∧
      0 ≤ γ (π 3) ∧ 0 ≤ γ (π 4) ∧ 0 ≤ γ (π 5) := by
  obtain ⟨α₀, ⟨s₀, hs₀⟩, hα₀_sum, hα₀_x, hα₀_y, hα₀_z⟩ :=
    radon_affine_dependence_R3 (fun i : Fin 5 => p i.castSucc)
  let α₁ : Fin 6 → ℝ := fun i => if h : (i : ℕ) < 5 then α₀ ⟨(i : ℕ), h⟩ else 0
  have hα₁_cast (m : Fin 5) : α₁ m.castSucc = α₀ m := by
    simp [α₁, m.isLt]
  have hα₁_5 : α₁ 5 = 0 := by
    simp [α₁]
  have hα₁_nz : ∃ s : Fin 6, α₁ s ≠ 0 := ⟨s₀.castSucc, by rw [hα₁_cast]; exact hs₀⟩
  have hα₁_sum : (∑ s : Fin 6, α₁ s) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [hα₁_cast, hα₁_5, hα₀_sum]
  have hα₁_x : (∑ s : Fin 6, α₁ s * (p s).1) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [hα₁_cast, hα₁_5, hα₀_x]
  have hα₁_y : (∑ s : Fin 6, α₁ s * (p s).2.1) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [hα₁_cast, hα₁_5, hα₀_y]
  have hα₁_z : (∑ s : Fin 6, α₁ s * (p s).2.2) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [hα₁_cast, hα₁_5, hα₀_z]
  let σ₁ : Equiv.Perm (Fin 6) := Tuple.sort α₁
  have hmono₁ : Monotone (α₁ ∘ σ₁) := Tuple.monotone_sort α₁
  by_cases hbal : α₁ (σ₁ 2) ≤ 0 ∧ 0 ≤ α₁ (σ₁ 3)
  · refine ⟨α₁, σ₁, hα₁_nz, hα₁_sum, hα₁_x, hα₁_y, hα₁_z, ?_, ?_, hbal.1, hbal.2, ?_, ?_⟩
    · exact le_trans (hmono₁ (by decide : (0 : Fin 6) ≤ 2)) hbal.1
    · exact le_trans (hmono₁ (by decide : (1 : Fin 6) ≤ 2)) hbal.1
    · exact le_trans hbal.2 (hmono₁ (by decide : (3 : Fin 6) ≤ 4))
    · exact le_trans hbal.2 (hmono₁ (by decide : (3 : Fin 6) ≤ 5))
  · -- Normalize signs so the sorted relation has `α (τ 3) < 0` (`4` negative + `1` zero + `1` pos)
    have hnorm :
        ∃ (α : Fin 6 → ℝ) (τ : Equiv.Perm (Fin 6)),
          α 5 = 0 ∧
          (∑ s : Fin 6, α s) = 0 ∧
          (∑ s : Fin 6, α s * (p s).1) = 0 ∧
          (∑ s : Fin 6, α s * (p s).2.1) = 0 ∧
          (∑ s : Fin 6, α s * (p s).2.2) = 0 ∧
          Monotone (α ∘ τ) ∧
          α (τ 3) < 0 := by
      by_cases h2 : α₁ (σ₁ 2) ≤ 0
      · have h3 : α₁ (σ₁ 3) < 0 := by
          by_contra hge
          exact hbal ⟨h2, not_lt.mp hge⟩
        exact ⟨α₁, σ₁, hα₁_5, hα₁_sum, hα₁_x, hα₁_y, hα₁_z, hmono₁, h3⟩
      · have h2pos : 0 < α₁ (σ₁ 2) := not_le.mp h2
        let α' : Fin 6 → ℝ := fun i => -α₁ i
        let τ : Equiv.Perm (Fin 6) := revPerm6.trans σ₁
        refine ⟨α', τ, by simp [α', hα₁_5], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [α', Finset.sum_neg_distrib, hα₁_sum]
        · simp [α', neg_mul, Finset.sum_neg_distrib, hα₁_x]
        · simp [α', neg_mul, Finset.sum_neg_distrib, hα₁_y]
        · simp [α', neg_mul, Finset.sum_neg_distrib, hα₁_z]
        · intro a b hab
          change -α₁ (σ₁ (Fin.rev a)) ≤ -α₁ (σ₁ (Fin.rev b))
          exact neg_le_neg (hmono₁ (Fin.rev_le_rev.mpr hab))
        · change -α₁ (σ₁ (Fin.rev 3)) < 0
          have hrev3 : Fin.rev (3 : Fin 6) = 2 := by decide
          rw [hrev3]
          linarith
    obtain ⟨α, τ, hα5, hα_sum, hα_x, hα_y, hα_z, hmono, hτ3⟩ := hnorm
    have hτ0 : α (τ 0) < 0 := lt_of_le_of_lt (hmono (by decide : (0 : Fin 6) ≤ 3)) hτ3
    have hτ1 : α (τ 1) < 0 := lt_of_le_of_lt (hmono (by decide : (1 : Fin 6) ≤ 3)) hτ3
    have hτ2 : α (τ 2) < 0 := lt_of_le_of_lt (hmono (by decide : (2 : Fin 6) ≤ 3)) hτ3
    have hsumτ : (∑ m : Fin 6, α (τ m)) = 0 := by
      rw [Equiv.sum_comp τ α, hα_sum]
    rw [Fin.sum_univ_six] at hsumτ
    have hτ4_eq5 : τ 4 = 5 := by
      have hm5 : α (τ (τ.symm 5)) = 0 := by simpa using hα5
      generalize hm : τ.symm 5 = m at hm5
      fin_cases m
      · change α (τ 0) = 0 at hm5; linarith
      · change α (τ 1) = 0 at hm5; linarith
      · change α (τ 2) = 0 at hm5; linarith
      · change α (τ 3) = 0 at hm5; linarith
      · change τ.symm 5 = 4 at hm
        exact (τ.symm_apply_eq.mp hm).symm
      · have hle4 : α (τ 4) ≤ α (τ 5) := hmono (by decide : (4 : Fin 6) ≤ 5)
        change α (τ 5) = 0 at hm5
        linarith
    have hατ4 : α (τ 4) = 0 := by rw [hτ4_eq5, hα5]
    have hτ5 : 0 < α (τ 5) := by linarith
    -- Second affine dependence on `{τ 0, τ 1, τ 2, τ 3, τ 4}` (omitting `τ 5`)
    obtain ⟨β₀, ⟨sb₀, hsb₀⟩, hβ₀_sum, hβ₀_x, hβ₀_y, hβ₀_z⟩ :=
      radon_affine_dependence_R3 (fun m : Fin 5 => p (τ m.castSucc))
    -- Normalize sign of `β₀` so `0 ≤ β₀ 4`
    have hβnorm :
        ∃ β₁ : Fin 5 → ℝ,
          (∃ sb : Fin 5, β₁ sb ≠ 0) ∧
          (∑ m : Fin 5, β₁ m) = 0 ∧
          (∑ m : Fin 5, β₁ m * (p (τ m.castSucc)).1) = 0 ∧
          (∑ m : Fin 5, β₁ m * (p (τ m.castSucc)).2.1) = 0 ∧
          (∑ m : Fin 5, β₁ m * (p (τ m.castSucc)).2.2) = 0 ∧
          0 ≤ β₁ 4 := by
      by_cases hb4 : 0 ≤ β₀ 4
      · exact ⟨β₀, ⟨sb₀, hsb₀⟩, hβ₀_sum, hβ₀_x, hβ₀_y, hβ₀_z, hb4⟩
      · refine ⟨fun m => -β₀ m, ⟨sb₀, neg_ne_zero.mpr hsb₀⟩, ?_, ?_, ?_, ?_, by linarith⟩
        · simp [Finset.sum_neg_distrib, hβ₀_sum]
        · simp [neg_mul, Finset.sum_neg_distrib, hβ₀_x]
        · simp [neg_mul, Finset.sum_neg_distrib, hβ₀_y]
        · simp [neg_mul, Finset.sum_neg_distrib, hβ₀_z]
    obtain ⟨β₁, ⟨sb, hsb⟩, hβ₁_sum, hβ₁_x, hβ₁_y, hβ₁_z, hβ₁_4⟩ := hβnorm
    let β : Fin 6 → ℝ := fun i =>
      if h : ((τ.symm i : Fin 6) : ℕ) < 5 then β₁ ⟨((τ.symm i : Fin 6) : ℕ), h⟩ else 0
    have hβ_apply_cast (m : Fin 5) : β (τ m.castSucc) = β₁ m := by
      simp [β, m.isLt]
    have hβ_τ5 : β (τ 5) = 0 := by
      simp [β]
    have hβ_τ4 : 0 ≤ β (τ 4) := by
      have h4 : (4 : Fin 6) = (4 : Fin 5).castSucc := rfl
      rw [h4, hβ_apply_cast]
      exact hβ₁_4
    have hβ_sum : (∑ s : Fin 6, β s) = 0 := by
      rw [← Equiv.sum_comp τ β, Fin.sum_univ_castSucc]
      simp [hβ_apply_cast, hβ_τ5, hβ₁_sum]
    have hβ_x : (∑ s : Fin 6, β s * (p s).1) = 0 := by
      rw [← Equiv.sum_comp τ (fun s => β s * (p s).1), Fin.sum_univ_castSucc]
      simp [hβ_apply_cast, hβ_τ5, hβ₁_x]
    have hβ_y : (∑ s : Fin 6, β s * (p s).2.1) = 0 := by
      rw [← Equiv.sum_comp τ (fun s => β s * (p s).2.1), Fin.sum_univ_castSucc]
      simp [hβ_apply_cast, hβ_τ5, hβ₁_y]
    have hβ_z : (∑ s : Fin 6, β s * (p s).2.2) = 0 := by
      rw [← Equiv.sum_comp τ (fun s => β s * (p s).2.2), Fin.sum_univ_castSucc]
      simp [hβ_apply_cast, hβ_τ5, hβ₁_z]
    -- Sort the 4 ratios `r k = β (τ k) / (-α (τ k))` for `k ∈ {0, 1, 2, 3}`
    let jIdx (k : Fin 4) : Fin 6 := τ k.castSucc.castSucc
    have ha_pos : ∀ k : Fin 4, 0 < -α (jIdx k) := by
      intro k
      fin_cases k <;> dsimp [jIdx] <;> linarith
    let r : Fin 4 → ℝ := fun k => β (jIdx k) / (-α (jIdx k))
    let ρ : Equiv.Perm (Fin 4) := Tuple.sort r
    have hr_mono : Monotone (r ∘ ρ) := Tuple.monotone_sort r
    let j (k : Fin 4) : Fin 6 := jIdx (ρ k)
    let a₂ : ℝ := -α (j 2)
    let b₂ : ℝ := β (j 2)
    have ha₂_pos : 0 < a₂ := ha_pos (ρ 2)
    let γ : Fin 6 → ℝ := fun i => b₂ * α i + a₂ * β i
    have hγ_sum : (∑ s : Fin 6, γ s) = 0 := by
      simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hα_sum, hβ_sum, mul_zero, add_zero]
    have hγ_x : (∑ s : Fin 6, γ s * (p s).1) = 0 := by
      have hrew : (∑ s : Fin 6, (b₂ * α s + a₂ * β s) * (p s).1) =
          b₂ * (∑ s : Fin 6, α s * (p s).1) + a₂ * (∑ s : Fin 6, β s * (p s).1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      dsimp [γ]
      rw [hrew, hα_x, hβ_x]
      ring
    have hγ_y : (∑ s : Fin 6, γ s * (p s).2.1) = 0 := by
      have hrew : (∑ s : Fin 6, (b₂ * α s + a₂ * β s) * (p s).2.1) =
          b₂ * (∑ s : Fin 6, α s * (p s).2.1) + a₂ * (∑ s : Fin 6, β s * (p s).2.1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      dsimp [γ]
      rw [hrew, hα_y, hβ_y]
      ring
    have hγ_z : (∑ s : Fin 6, γ s * (p s).2.2) = 0 := by
      have hrew : (∑ s : Fin 6, (b₂ * α s + a₂ * β s) * (p s).2.2) =
          b₂ * (∑ s : Fin 6, α s * (p s).2.2) + a₂ * (∑ s : Fin 6, β s * (p s).2.2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      dsimp [γ]
      rw [hrew, hα_z, hβ_z]
      ring
    have hγ_nz : ∃ s : Fin 6, γ s ≠ 0 := by
      by_cases hb₂ : b₂ = 0
      · refine ⟨τ sb.castSucc, ?_⟩
        dsimp [γ]
        rw [hb₂, zero_mul, zero_add, hβ_apply_cast]
        exact mul_ne_zero (ne_of_gt ha₂_pos) hsb
      · refine ⟨τ 5, ?_⟩
        dsimp [γ]
        rw [hβ_τ5, mul_zero, add_zero]
        exact mul_ne_zero hb₂ (ne_of_gt hτ5)
    have hγ_j2 : γ (j 2) = 0 := by
      dsimp [γ, a₂, b₂]
      ring
    have hγ_j0 : γ (j 0) ≤ 0 := by
      have hle : r (ρ 0) ≤ r (ρ 2) := hr_mono (by decide : (0 : Fin 4) ≤ 2)
      dsimp [r, j] at hle
      have ha₀ : 0 < -α (j 0) := ha_pos (ρ 0)
      rw [div_le_div_iff₀ ha₀ ha₂_pos] at hle
      dsimp [γ, a₂, b₂]
      linarith
    have hγ_j1 : γ (j 1) ≤ 0 := by
      have hle : r (ρ 1) ≤ r (ρ 2) := hr_mono (by decide : (1 : Fin 4) ≤ 2)
      dsimp [r, j] at hle
      have ha₁ : 0 < -α (j 1) := ha_pos (ρ 1)
      rw [div_le_div_iff₀ ha₁ ha₂_pos] at hle
      dsimp [γ, a₂, b₂]
      linarith
    have hγ_j3 : 0 ≤ γ (j 3) := by
      have hle : r (ρ 2) ≤ r (ρ 3) := hr_mono (by decide : (2 : Fin 4) ≤ 3)
      dsimp [r, j] at hle
      have ha₃ : 0 < -α (j 3) := ha_pos (ρ 3)
      rw [div_le_div_iff₀ ha₂_pos ha₃] at hle
      dsimp [γ, a₂, b₂]
      linarith
    have hγ_τ4 : 0 ≤ γ (τ 4) := by
      dsimp [γ]
      rw [hατ4, mul_zero, zero_add]
      exact mul_nonneg (le_of_lt ha₂_pos) hβ_τ4
    let ρ₆ : Equiv.Perm (Fin 6) := liftCastSuccPerm (liftCastSuccPerm ρ)
    let π₀ : Equiv.Perm (Fin 6) := ρ₆.trans τ
    have hπ₀_0 : π₀ 0 = j 0 := rfl
    have hπ₀_1 : π₀ 1 = j 1 := rfl
    have hπ₀_2 : π₀ 2 = j 2 := rfl
    have hπ₀_3 : π₀ 3 = j 3 := rfl
    have hπ₀_4 : π₀ 4 = τ 4 := rfl
    have hπ₀_5 : π₀ 5 = τ 5 := rfl
    rcases le_total (γ (τ 5)) 0 with hτ5_neg | hτ5_pos
    · let π : Equiv.Perm (Fin 6) := (Equiv.swap (2 : Fin 6) (5 : Fin 6)).trans π₀
      refine ⟨γ, π, hγ_nz, hγ_sum, hγ_x, hγ_y, hγ_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change γ (π₀ (Equiv.swap (2 : Fin 6) 5 0)) ≤ 0
        have hs : Equiv.swap (2 : Fin 6) 5 0 = 0 := by decide
        rw [hs, hπ₀_0]; exact hγ_j0
      · change γ (π₀ (Equiv.swap (2 : Fin 6) 5 1)) ≤ 0
        have hs : Equiv.swap (2 : Fin 6) 5 1 = 1 := by decide
        rw [hs, hπ₀_1]; exact hγ_j1
      · change γ (π₀ (Equiv.swap (2 : Fin 6) 5 2)) ≤ 0
        have hs : Equiv.swap (2 : Fin 6) 5 2 = 5 := by decide
        rw [hs, hπ₀_5]; exact hτ5_neg
      · change 0 ≤ γ (π₀ (Equiv.swap (2 : Fin 6) 5 3))
        have hs : Equiv.swap (2 : Fin 6) 5 3 = 3 := by decide
        rw [hs, hπ₀_3]; exact hγ_j3
      · change 0 ≤ γ (π₀ (Equiv.swap (2 : Fin 6) 5 4))
        have hs : Equiv.swap (2 : Fin 6) 5 4 = 4 := by decide
        rw [hs, hπ₀_4]; exact hγ_τ4
      · change 0 ≤ γ (π₀ (Equiv.swap (2 : Fin 6) 5 5))
        have hs : Equiv.swap (2 : Fin 6) 5 5 = 2 := by decide
        rw [hs, hπ₀_2, hγ_j2]
    · refine ⟨γ, π₀, hγ_nz, hγ_sum, hγ_x, hγ_y, hγ_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hπ₀_0]; exact hγ_j0
      · rw [hπ₀_1]; exact hγ_j1
      · rw [hπ₀_2, hγ_j2]
      · rw [hπ₀_3]; exact hγ_j3
      · rw [hπ₀_4]; exact hγ_τ4
      · rw [hπ₀_5]; exact hτ5_pos

/-- **Two-Ball Exclusion under a Balanced `3 + 3` Signed Radon Relation**:
Given `(γ, π)` as in `exists_balanced_radon_R3`, the complementary `3`-element subsets
`V = {π 0, π 1, π 2}` and `U = {π 3, π 4, π 5}` cannot both be separated from each other by
open balls in `ℝ³`. -/
theorem signed_affine_two_ball_exclusion
    (p : Fin 6 → ℝ × ℝ × ℝ) (γ : Fin 6 → ℝ) (π : Equiv.Perm (Fin 6))
    (hnz : ∃ s : Fin 6, γ s ≠ 0)
    (hsum : (∑ s : Fin 6, γ s) = 0)
    (hx : (∑ s : Fin 6, γ s * (p s).1) = 0)
    (hy : (∑ s : Fin 6, γ s * (p s).2.1) = 0)
    (hz : (∑ s : Fin 6, γ s * (p s).2.2) = 0)
    (h0 : γ (π 0) ≤ 0) (h1 : γ (π 1) ≤ 0) (h2 : γ (π 2) ≤ 0)
    (h3 : 0 ≤ γ (π 3)) (h4 : 0 ≤ γ (π 4)) (h5 : 0 ≤ γ (π 5))
    (cU cV : ℝ × ℝ × ℝ) (RU2 RV2 : ℝ)
    (hU_in : sqDistR3 (p (π 3)) cU < RU2 ∧ sqDistR3 (p (π 4)) cU < RU2 ∧
      sqDistR3 (p (π 5)) cU < RU2)
    (hU_out : RU2 ≤ sqDistR3 (p (π 0)) cU ∧ RU2 ≤ sqDistR3 (p (π 1)) cU ∧
      RU2 ≤ sqDistR3 (p (π 2)) cU)
    (hV_in : sqDistR3 (p (π 0)) cV < RV2 ∧ sqDistR3 (p (π 1)) cV < RV2 ∧
      sqDistR3 (p (π 2)) cV < RV2)
    (hV_out : RV2 ≤ sqDistR3 (p (π 3)) cV ∧ RV2 ≤ sqDistR3 (p (π 4)) cV ∧
      RV2 ≤ sqDistR3 (p (π 5)) cV) :
    False := by
  let Δ : Fin 6 → ℝ := fun i => (RU2 - sqDistR3 (p i) cU) - (RV2 - sqDistR3 (p i) cV)
  have hΔ_zero : (∑ m : Fin 6, γ (π m) * Δ (π m)) = 0 := by
    rw [Equiv.sum_comp π (fun i => γ i * Δ i)]
    have hlin :
        (∑ i : Fin 6, γ i * Δ i) =
          2 * (cU.1 - cV.1) * (∑ i : Fin 6, γ i * (p i).1) +
            2 * (cU.2.1 - cV.2.1) * (∑ i : Fin 6, γ i * (p i).2.1) +
            2 * (cU.2.2 - cV.2.2) * (∑ i : Fin 6, γ i * (p i).2.2) +
            (RU2 - RV2 - sqDistR3 cU (0, 0, 0) + sqDistR3 cV (0, 0, 0)) * (∑ i : Fin 6, γ i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [Δ]
      rw [two_ball_potential_diff (p i) cU cV RU2 RV2]
      ring
    rw [hlin, hx, hy, hz, hsum]
    ring
  have hΔ0 : Δ (π 0) < 0 := by dsimp [Δ]; linarith [hU_out.1, hV_in.1]
  have hΔ1 : Δ (π 1) < 0 := by dsimp [Δ]; linarith [hU_out.2.1, hV_in.2.1]
  have hΔ2 : Δ (π 2) < 0 := by dsimp [Δ]; linarith [hU_out.2.2, hV_in.2.2]
  have hΔ3 : 0 < Δ (π 3) := by dsimp [Δ]; linarith [hU_in.1, hV_out.1]
  have hΔ4 : 0 < Δ (π 4) := by dsimp [Δ]; linarith [hU_in.2.1, hV_out.2.1]
  have hΔ5 : 0 < Δ (π 5) := by dsimp [Δ]; linarith [hU_in.2.2, hV_out.2.2]
  have hp0 : 0 ≤ γ (π 0) * Δ (π 0) := mul_nonneg_of_nonpos_of_nonpos h0 (le_of_lt hΔ0)
  have hp1 : 0 ≤ γ (π 1) * Δ (π 1) := mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt hΔ1)
  have hp2 : 0 ≤ γ (π 2) * Δ (π 2) := mul_nonneg_of_nonpos_of_nonpos h2 (le_of_lt hΔ2)
  have hp3 : 0 ≤ γ (π 3) * Δ (π 3) := mul_nonneg h3 (le_of_lt hΔ3)
  have hp4 : 0 ≤ γ (π 4) * Δ (π 4) := mul_nonneg h4 (le_of_lt hΔ4)
  have hp5 : 0 ≤ γ (π 5) * Δ (π 5) := mul_nonneg h5 (le_of_lt hΔ5)
  rw [Fin.sum_univ_six] at hΔ_zero
  obtain ⟨s, hs⟩ := hnz
  have hπs : γ (π (π.symm s)) ≠ 0 := by simpa using hs
  generalize π.symm s = m at hπs
  fin_cases m
  · have hstrict : 0 < γ (π 0) * Δ (π 0) :=
      mul_pos_of_neg_of_neg (lt_of_le_of_ne h0 hπs) hΔ0
    linarith
  · have hstrict : 0 < γ (π 1) * Δ (π 1) :=
      mul_pos_of_neg_of_neg (lt_of_le_of_ne h1 hπs) hΔ1
    linarith
  · have hstrict : 0 < γ (π 2) * Δ (π 2) :=
      mul_pos_of_neg_of_neg (lt_of_le_of_ne h2 hπs) hΔ2
    linarith
  · have hstrict : 0 < γ (π 3) * Δ (π 3) :=
      mul_pos (lt_of_le_of_ne h3 (Ne.symm hπs)) hΔ3
    linarith
  · have hstrict : 0 < γ (π 4) * Δ (π 4) :=
      mul_pos (lt_of_le_of_ne h4 (Ne.symm hπs)) hΔ4
    linarith
  · have hstrict : 0 < γ (π 5) * Δ (π 5) :=
      mul_pos (lt_of_le_of_ne h5 (Ne.symm hπs)) hΔ5
    linarith

/-- Base case `N = 6` (`H_6 ≤ 3`): every `6`-point configuration in `ℝ³` admits a `3`-element index
subset hitting every continuous open ball `B(c, R2)` that contains at least `3` distinct indices. -/
theorem three_ball_net_six (P : Fin 6 → ℝ × ℝ × ℝ) :
    ∃ net : Finset (Fin 6),
      net.card = 3 ∧
      ∀ (c : ℝ × ℝ × ℝ) (R2 : ℝ) (i₀ i₁ i₂ : Fin 6),
        i₀ < i₁ → i₁ < i₂ →
        sqDistR3 (P i₀) c < R2 → sqDistR3 (P i₁) c < R2 → sqDistR3 (P i₂) c < R2 →
        ∃ j ∈ net, sqDistR3 (P j) c < R2 := by
  obtain ⟨γ, π, hnz, hsum, hx, hy, hz, h0, h1, h2, h3, h4, h5⟩ := exists_balanced_radon_R3 P
  let V : Finset (Fin 6) := {π 0, π 1, π 2}
  let U : Finset (Fin 6) := {π 3, π 4, π 5}
  have hV_card : V.card = 3 := by
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    dsimp [V]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hU_card : U.card = 3 := by
    have h34 : π 3 ≠ π 4 := π.injective.ne (by decide)
    have h35 : π 3 ≠ π 5 := π.injective.ne (by decide)
    have h45 : π 4 ≠ π 5 := π.injective.ne (by decide)
    dsimp [U]
    rw [Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
  have hpart : ∀ i : Fin 6, i ∉ V ↔ i ∈ U := by
    intro i
    rw [← π.apply_symm_apply i]
    simp only [V, U, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
    generalize π.symm i = m
    fin_cases m <;> decide
  have hpart' : ∀ i : Fin 6, i ∉ U ↔ i ∈ V := by
    intro i
    have hp := hpart i
    tauto
  by_cases hU_sep :
      ∃ (cU : ℝ × ℝ × ℝ) (RU2 : ℝ),
        (sqDistR3 (P (π 3)) cU < RU2 ∧ sqDistR3 (P (π 4)) cU < RU2 ∧
          sqDistR3 (P (π 5)) cU < RU2) ∧
        (RU2 ≤ sqDistR3 (P (π 0)) cU ∧ RU2 ≤ sqDistR3 (P (π 1)) cU ∧
          RU2 ≤ sqDistR3 (P (π 2)) cU)
  · obtain ⟨cU, RU2, hU_in, hU_out⟩ := hU_sep
    refine ⟨U, hU_card, ?_⟩
    intro cV RV2 i₀ i₁ i₂ h01 h12 hi₀ hi₁ hi₂
    by_contra hmiss
    have hU_miss : ∀ j ∈ U, RV2 ≤ sqDistR3 (P j) cV := by
      intro j hj
      by_contra hlt
      exact hmiss ⟨j, hj, not_le.mp hlt⟩
    have hV_out :
        RV2 ≤ sqDistR3 (P (π 3)) cV ∧ RV2 ≤ sqDistR3 (P (π 4)) cV ∧
          RV2 ≤ sqDistR3 (P (π 5)) cV :=
      ⟨hU_miss (π 3) (by simp [U]), hU_miss (π 4) (by simp [U]), hU_miss (π 5) (by simp [U])⟩
    let T : Finset (Fin 6) := {i₀, i₁, i₂}
    have hT_sub : T ⊆ V := by
      intro x hx
      rw [← hpart' x]
      intro hxU
      have hge := hU_miss x hxU
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    have hT_card : T.card = 3 := by
      have hn01 : i₀ ≠ i₁ := ne_of_lt h01
      have hn12 : i₁ ≠ i₂ := ne_of_lt h12
      have hn02 : i₀ ≠ i₂ := ne_of_lt (lt_trans h01 h12)
      dsimp [T]
      rw [Finset.card_insert_of_notMem (by simp [hn01, hn02]),
        Finset.card_insert_of_notMem (by simp [hn12]), Finset.card_singleton]
    have hTV : T = V := Finset.eq_of_subset_of_card_le hT_sub (by omega)
    have h_inV : ∀ x ∈ V, sqDistR3 (P x) cV < RV2 := by
      intro x hx
      rw [← hTV] at hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hV_in :
        sqDistR3 (P (π 0)) cV < RV2 ∧ sqDistR3 (P (π 1)) cV < RV2 ∧
          sqDistR3 (P (π 2)) cV < RV2 :=
      ⟨h_inV (π 0) (by simp [V]), h_inV (π 1) (by simp [V]), h_inV (π 2) (by simp [V])⟩
    exact signed_affine_two_ball_exclusion P γ π hnz hsum hx hy hz h0 h1 h2 h3 h4 h5
      cU cV RU2 RV2 hU_in hU_out hV_in hV_out
  · refine ⟨V, hV_card, ?_⟩
    intro cU RU2 i₀ i₁ i₂ h01 h12 hi₀ hi₁ hi₂
    by_contra hmiss
    have hV_miss : ∀ j ∈ V, RU2 ≤ sqDistR3 (P j) cU := by
      intro j hj
      by_contra hlt
      exact hmiss ⟨j, hj, not_le.mp hlt⟩
    have hU_out :
        RU2 ≤ sqDistR3 (P (π 0)) cU ∧ RU2 ≤ sqDistR3 (P (π 1)) cU ∧
          RU2 ≤ sqDistR3 (P (π 2)) cU :=
      ⟨hV_miss (π 0) (by simp [V]), hV_miss (π 1) (by simp [V]), hV_miss (π 2) (by simp [V])⟩
    let T : Finset (Fin 6) := {i₀, i₁, i₂}
    have hT_sub : T ⊆ U := by
      intro x hx
      rw [← hpart x]
      intro hxV
      have hge := hV_miss x hxV
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    have hT_card : T.card = 3 := by
      have hn01 : i₀ ≠ i₁ := ne_of_lt h01
      have hn12 : i₁ ≠ i₂ := ne_of_lt h12
      have hn02 : i₀ ≠ i₂ := ne_of_lt (lt_trans h01 h12)
      dsimp [T]
      rw [Finset.card_insert_of_notMem (by simp [hn01, hn02]),
        Finset.card_insert_of_notMem (by simp [hn12]), Finset.card_singleton]
    have hTU : T = U := Finset.eq_of_subset_of_card_le hT_sub (by omega)
    have h_inU : ∀ x ∈ U, sqDistR3 (P x) cU < RU2 := by
      intro x hx
      rw [← hTU] at hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hU_in :
        sqDistR3 (P (π 3)) cU < RU2 ∧ sqDistR3 (P (π 4)) cU < RU2 ∧
          sqDistR3 (P (π 5)) cU < RU2 :=
      ⟨h_inU (π 3) (by simp [U]), h_inU (π 4) (by simp [U]), h_inU (π 5) (by simp [U])⟩
    exact hU_sep ⟨cU, RU2, hU_in, hU_out⟩

/-- **Universal `3`-Point Open-Ball Hitting Ceiling (`H_N ≤ N - 3`, Theorem 1.3(2) & Lemma 5.2)**:
For every `N ≥ 6` and every `N`-point family `P : Fin N → ℝ × ℝ × ℝ`, there exists an
`(N - 3)`-element index subset `net : Finset (Fin N)` hitting every continuous open ball `B(c, R2)`
in `ℝ³` that contains at least `3` distinct indices of `P`. -/
theorem universal_three_ball_net_le_sub_three :
    ∀ (N : ℕ), 6 ≤ N →
      ∀ (P : Fin N → ℝ × ℝ × ℝ),
        ∃ net : Finset (Fin N),
          net.card = N - 3 ∧
          ∀ (c : ℝ × ℝ × ℝ) (R2 : ℝ) (i₀ i₁ i₂ : Fin N),
            i₀ < i₁ → i₁ < i₂ →
            sqDistR3 (P i₀) c < R2 → sqDistR3 (P i₁) c < R2 → sqDistR3 (P i₂) c < R2 →
            ∃ j ∈ net, sqDistR3 (P j) c < R2
  | N, hN => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 6 + k := ⟨N - 6, by omega⟩
    induction k with
    | zero =>
      intro P
      exact three_ball_net_six P
    | succ k ih =>
      intro P
      obtain ⟨net', hcard', hhit'⟩ :=
        ih (by omega) (fun i : Fin (6 + k) => P i.castSucc)
      let net : Finset (Fin (6 + k + 1)) :=
        insert (Fin.last (6 + k)) (net'.map Fin.castSuccEmb)
      have hnotMem : Fin.last (6 + k) ∉ net'.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        rintro ⟨x, _, hEq⟩
        exact Fin.castSucc_ne_last x hEq
      have hcard : net.card = 6 + (k + 1) - 3 := by
        dsimp [net]
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hcard']
        omega
      refine ⟨net, hcard, ?_⟩
      intro c R2 i₀ i₁ i₂ h01 h12 hi₀ hi₁ hi₂
      by_cases hlast : sqDistR3 (P (Fin.last (6 + k))) c < R2
      · exact ⟨Fin.last (6 + k), Finset.mem_insert_self _ _, hlast⟩
      · have hne₂ : i₂ ≠ Fin.last (6 + k) := fun h => hlast (h ▸ hi₂)
        have hne₁ : i₁ ≠ Fin.last (6 + k) :=
          ne_of_lt (lt_of_lt_of_le h12 (Fin.le_last i₂))
        have hne₀ : i₀ ≠ Fin.last (6 + k) :=
          ne_of_lt (lt_of_lt_of_le h01 (le_trans (le_of_lt h12) (Fin.le_last i₂)))
        let j₀ : Fin (6 + k) := i₀.castPred hne₀
        let j₁ : Fin (6 + k) := i₁.castPred hne₁
        let j₂ : Fin (6 + k) := i₂.castPred hne₂
        have hj01 : j₀ < j₁ := by
          rw [← Fin.castSucc_lt_castSucc_iff]
          simpa [j₀, j₁] using h01
        have hj12 : j₁ < j₂ := by
          rw [← Fin.castSucc_lt_castSucc_iff]
          simpa [j₁, j₂] using h12
        have hji₀ : sqDistR3 (P j₀.castSucc) c < R2 := by simpa [j₀] using hi₀
        have hji₁ : sqDistR3 (P j₁.castSucc) c < R2 := by simpa [j₁] using hi₁
        have hji₂ : sqDistR3 (P j₂.castSucc) c < R2 := by simpa [j₂] using hi₂
        obtain ⟨j', hj'mem, hj'in⟩ := hhit' c R2 j₀ j₁ j₂ hj01 hj12 hji₀ hji₁ hji₂
        refine ⟨j'.castSucc, ?_, hj'in⟩
        dsimp [net]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j', hj'mem, rfl⟩)

end HuaKongLean.Core.Geometry
