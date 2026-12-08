/-
Copyright (c) 2026 HuaKongLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HuaKongLean
-/
module

public import HuaKongLean.Campaigns.Ball3DEpsNet.Challenge
public import HuaKongLean.Campaigns.Ball3DEpsNet.Lemmas.TetrahedralAndSeparations
public import HuaKongLean.Core.Geometry.RadonParaboloid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Frontier Pillars 5 & 6: Continuous Resolution of `H_9 = 6`, `H_{10} = 7` & Primal Obstructions

Formalizes the two Phase 2 frontier specifications promoted into `Challenge.lean`:

1. **`critical_three_ball_proof : CriticalThreeBallSpec`**:
   - Universal continuous `3`-point open-ball upper bound `H_N ≤ N - 3` (`N ≥ 6`) over `ℝ³` imported
     directly from `HuaKongLean.Core.Geometry.universal_three_ball_net_le_sub_three`.
   - Matching continuous `ℝ³`-ball lower bounds `H_9 ≥ 6` on `pointsP9_3_optimal` (`36` rational
     killer open balls) and `H_{10} ≥ 7` on `pointsP10_3_optimal` (`54` rational killer open balls),
     establishing `(H_6, H_7, H_8, H_9, H_{10}) = (3, 4, 5, 6, 7)`.
2. **`primal_gap_obstructions_proof : PrimalGapObstructionsSpec`**:
   - Clifford-torus `S³` radial Cauchy–Schwarz deficit on `S¹ × S¹ ⊂ S³`.
   - Two-lens disconnection of `(E_tall \ E_wide) ∩ {x ≥ 0}` across `{y = 0}` between `(0, ±2)`.
   - Exact `VCdim = 4 > 3` (`16`-subset) shattering separation between left-anchored open ellipses
     (`c_x ≤ 0`) and left-anchored `3`-sided rectangles in `{x > 0}`.
-/

@[expose] public section

namespace HuaKongLean.Campaigns.Ball3DEpsNet

/-! ### 1. Shared Continuous Lifting Helpers from `ℤ³` Certificates to `ℝ³` Open Balls -/

private theorem embedZ3ToR3_injective_of_injective {n : ℕ} {p : Fin n → ℤ × ℤ × ℤ}
    (hinj : ∀ i j : Fin n, p i = p j → i = j) :
    Function.Injective (fun i : Fin n => embedZ3ToR3 (p i)) := by
  intro i j hEq
  unfold embedZ3ToR3 at hEq
  rcases Prod.mk.inj hEq with ⟨hx, hyz⟩
  rcases Prod.mk.inj hyz with ⟨hy, hz⟩
  apply hinj
  exact Prod.ext (Int.cast_injective hx) (Prod.ext (Int.cast_injective hy) (Int.cast_injective hz))

private theorem exists_ordered_four_of_card {n : ℕ} (S : Finset (Fin n)) (hS : 4 ≤ S.card) :
    ∃ a b c d : Fin n,
      a < b ∧ b < c ∧ c < d ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by
  have h0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h0
  have ha : a ∈ S := S.min'_mem h0
  let S₁ := S.erase a
  have hc₁ : 3 ≤ S₁.card := by
    dsimp [S₁]
    rw [Finset.card_erase_of_mem ha]
    omega
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := S₁.min' h1
  have hb₁ : b ∈ S₁ := S₁.min'_mem h1
  have hb : b ∈ S := Finset.mem_of_mem_erase hb₁
  have hab : a < b := lt_of_le_of_ne (S.min'_le b hb) (Finset.ne_of_mem_erase hb₁).symm
  let S₂ := S₁.erase b
  have hc₂ : 2 ≤ S₂.card := by
    dsimp [S₂]
    rw [Finset.card_erase_of_mem hb₁]
    omega
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let c := S₂.min' h2
  have hc₂m : c ∈ S₂ := S₂.min'_mem h2
  have hc₁m : c ∈ S₁ := Finset.mem_of_mem_erase hc₂m
  have hc : c ∈ S := Finset.mem_of_mem_erase hc₁m
  have hbc : b < c := lt_of_le_of_ne (S₁.min'_le c hc₁m) (Finset.ne_of_mem_erase hc₂m).symm
  let S₃ := S₂.erase c
  have hc₃ : 1 ≤ S₃.card := by
    dsimp [S₃]
    rw [Finset.card_erase_of_mem hc₂m]
    omega
  have h3 : S₃.Nonempty := Finset.card_pos.mp (by omega)
  let d := S₃.min' h3
  have hd₃ : d ∈ S₃ := S₃.min'_mem h3
  have hd₂ : d ∈ S₂ := Finset.mem_of_mem_erase hd₃
  have hd : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd₂)
  have hcd : c < d := lt_of_le_of_ne (S₂.min'_le d hd₂) (Finset.ne_of_mem_erase hd₃).symm
  exact ⟨a, b, c, d, hab, hbc, hcd, ha, hb, hc, hd⟩

private theorem sqDist3_embedZ3_scaled (q cZ : ℤ × ℤ × ℤ) (D : ℤ) (hD : 0 < D) :
    (D : ℝ) ^ 2 *
        sqDist3 (embedZ3ToR3 q)
          ((cZ.1 : ℝ) / (D : ℝ), (cZ.2.1 : ℝ) / (D : ℝ), (cZ.2.2 : ℝ) / (D : ℝ)) =
      ((sqDist3Z (scalePt3Z D q) cZ : ℤ) : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD : (0 : ℝ) < (D : ℝ))
  unfold sqDist3 embedZ3ToR3 sqDist3Z scalePt3Z
  push_cast
  field_simp [hDr]

private theorem sqDist3_lt_of_sqDist3Z_lt {q cZ : ℤ × ℤ × ℤ} {D M : ℤ}
    (hD : 0 < D) (hlt : sqDist3Z (scalePt3Z D q) cZ < M) :
    sqDist3 (embedZ3ToR3 q)
      ((cZ.1 : ℝ) / (D : ℝ), (cZ.2.1 : ℝ) / (D : ℝ), (cZ.2.2 : ℝ) / (D : ℝ)) <
      (M : ℝ) / (D : ℝ) ^ 2 := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDr
  have hltR : ((sqDist3Z (scalePt3Z D q) cZ : ℤ) : ℝ) < (M : ℝ) := by exact_mod_cast hlt
  have hsc := sqDist3_embedZ3_scaled q cZ D hD
  have hmul : ((M : ℝ) / (D : ℝ) ^ 2) * (D : ℝ) ^ 2 = (M : ℝ) :=
    div_mul_cancel₀ (M : ℝ) (ne_of_gt hD2)
  nlinarith

private theorem sqDist3_ge_of_sqDist3Z_ge {q cZ : ℤ × ℤ × ℤ} {D M : ℤ}
    (hD : 0 < D) (hge : ¬ sqDist3Z (scalePt3Z D q) cZ < M) :
    (M : ℝ) / (D : ℝ) ^ 2 ≤
      sqDist3 (embedZ3ToR3 q)
        ((cZ.1 : ℝ) / (D : ℝ), (cZ.2.1 : ℝ) / (D : ℝ), (cZ.2.2 : ℝ) / (D : ℝ)) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDr
  have hgeZ : M ≤ sqDist3Z (scalePt3Z D q) cZ := not_lt.mp hge
  have hgeR : (M : ℝ) ≤ ((sqDist3Z (scalePt3Z D q) cZ : ℤ) : ℝ) := by exact_mod_cast hgeZ
  have hsc := sqDist3_embedZ3_scaled q cZ D hD
  have hmul : ((M : ℝ) / (D : ℝ) ^ 2) * (D : ℝ) ^ 2 = (M : ℝ) :=
    div_mul_cancel₀ (M : ℝ) (ne_of_gt hD2)
  nlinarith

/-! ### 2. `54`-Ball Kernel Certificate for `P*_{10,3}` (`H_{10} = 7`) & `CriticalThreeBallSpec` -/

/-- `54` explicit rational open balls `(D, (X, Y, Z), M)` (`D > 0, M > 0`) on `pointsP10_3_optimal`,
each cutting out an exact `3`-point full-sample trace across all `10` points and collectively
covering all `C(10, 4) = 210` `4`-tuples (`H_{10} ≥ 7`). -/
def h10KillerBalls54 (k : Fin 54) : ℤ × (ℤ × ℤ × ℤ) × ℤ :=
  match (k : ℕ) with
  |  0 => (1022550, ((194561896, -288313768, -212828472), 153611753492862074))
  |  1 => (12728, ((792128, -548401, -2254737), 5016769632658))
  |  2 => (570472, ((-28347713, -47161647, 15997434), 3634998157721366))
  |  3 => (66470, ((-5094362, 6015032, -4614464), 79958477830614))
  |  4 => (3778, ((2078970, -3166818, 1474217), 16571792917287))
  |  5 => (1552, ((15665536, -24667765, 10952725), 973990255441362))
  |  6 => (1398254, ((228474641, -331745045, -248534830), 208115980937915728))
  |  7 => (36478, ((-3261916, 6493728, -4376236), 69599429135814))
  |  8 => (238544, ((26408559, 10428503, 20644937), 983735031000451))
  |  9 => (8838, ((-60757381, 32545319, 56654671), 7973211610510809))
  | 10 => (1173200, ((-188140361, -138321055, 134438252), 62934888795808450))
  | 11 => (412066, ((14818052, -11051013, 12733565), 643377087920988))
  | 12 => (221870, ((68583567, 51230640, 51972216), 9135843922618875))
  | 13 => (1626662, ((142075806, 10907772, 53079113), 24884639452411431))
  | 14 => (635312, ((48184625, 63127224, 39517856), 6028319388068993))
  | 15 => (545422, ((-38140730, 24357835, -23433124), 2517719314988267))
  | 16 => (396344, ((18435277, -4841528, -71373326), 4486945652290045))
  | 17 => (26404, ((-1399654, -1874561, 628277), 6592823868174))
  | 18 => (971550, ((176632868, 151842407, 243424578), 94923892451060507))
  | 19 => (412066, ((14820813, -11044361, 12739440), 643376610987808))
  | 20 => (412066, ((14815290, -11047071, 12735374), 643296908165883))
  | 21 => (167854, ((-17404147, 46226270, -29570320), 3233173817270871))
  | 22 => (334446, ((-58061802, -25998826, 44400482), 5678183921301746))
  | 23 => (23464, ((-3762355, -2766009, 2688376), 25167399992618))
  | 24 => (88554, ((-491744, 1141237, -10374181), 82924620050832))
  | 25 => (1246906, ((57910920, -15925820, -220760764), 43274893091772262))
  | 26 => (240214, ((-14079848, 12527389, -3415865), 401944760273956))
  | 27 => (221870, ((68576587, 51227580, 51969101), 9134346278014100))
  | 28 => (63640, ((3965684, -2751301, -11274025), 125511143199562))
  | 29 => (88868, ((-10241643, 2086154, 985918), 96916401068753))
  | 30 => (1398254, ((228471752, -331747973, -248528001), 208113522394840444))
  | 31 => (1626662, ((142074393, 10898118, 53081670), 24884356152249363))
  | 32 => (1553408, ((230999639, -330596025, -250299959), 210912450430915347))
  | 33 => (170458, ((38718300, -48327090, -40792061), 5182024964904087))
  | 34 => (20972, ((-1856505, 1128921, -451600), 5198847654930))
  | 35 => (149532, ((-18420016, -15859770, 12787493), 658169880196781))
  | 36 => (167582, ((6512158, -1513604, -28206647), 686705580370651))
  | 37 => (693596, ((-77975947, 48535796, -10823110), 8194272587534701))
  | 38 => (1532, ((218012, -259839, -182928), 135140621073))
  | 39 => (1398254, ((228493766, -331777933, -248551724), 208151739313569083))
  | 40 => (46928, ((-7524717, -5532179, 5377060), 100673819251202))
  | 41 => (249668, ((26235994, 20405079, 30771266), 1793840103780089))
  | 42 => (35816, ((-6587321, 15763434, -7977908), 346987462813653))
  | 43 => (1626662, ((142066885, 10915894, 53088925), 24884029696016736))
  | 44 => (8062, ((2769031, -2966130, -2835039), 23467673556512))
  | 45 => (1246906, ((57910483, -15925722, -220784615), 43282869294433640))
  | 46 => (1140944, ((-56688647, -94324997, 31996922), 14539678165557262))
  | 47 => (8062, ((2769303, -2966195, -2835250), 23470751889592))
  | 48 => (1140944, ((-56679181, -94316351, 31986494), 14537200624506382))
  | 49 => (66470, ((-5093143, 6015613, -4615516), 79964523119524))
  | 50 => (4318, ((784946, 674793, 1081747), 1874582182388))
  | 51 => (16136, ((1283303, 1829280, 1494498), 6092469294021))
  | 52 => (191944, ((-18055357, 11550140, -6339710), 455718410693101))
  | _  => (49546, ((-7347645, 13075257, -4846569), 248243268857097))

/-- Exact `3`-element traces `(i₀, i₁, i₂)` realized by `h10KillerBalls54` on `P*_{10,3}`. -/
def h10KillerTriples54 (k : Fin 54) : Fin 10 × Fin 10 × Fin 10 :=
  match (k : ℕ) with
  |  0 => (0, 1, 3)
  |  1 => (0, 2, 4)
  |  2 => (0, 5, 7)
  |  3 => (0, 6, 8)
  |  4 => (1, 2, 5)
  |  5 => (1, 4, 7)
  |  6 => (2, 3, 7)
  |  7 => (2, 6, 9)
  |  8 => (3, 4, 5)
  |  9 => (5, 8, 9)
  | 10 => (0, 1, 9)
  | 11 => (1, 2, 8)
  | 12 => (1, 3, 6)
  | 13 => (3, 4, 8)
  | 14 => (4, 5, 6)
  | 15 => (6, 7, 8)
  | 16 => (0, 3, 6)
  | 17 => (0, 7, 8)
  | 18 => (1, 3, 9)
  | 19 => (1, 5, 8)
  | 20 => (2, 5, 8)
  | 21 => (4, 6, 9)
  | 22 => (5, 7, 9)
  | 23 => (0, 5, 9)
  | 24 => (0, 6, 7)
  | 25 => (2, 4, 6)
  | 26 => (2, 8, 9)
  | 27 => (3, 5, 6)
  | 28 => (0, 2, 3)
  | 29 => (0, 7, 9)
  | 30 => (1, 2, 7)
  | 31 => (1, 4, 8)
  | 32 => (2, 4, 7)
  | 33 => (3, 4, 7)
  | 34 => (7, 8, 9)
  | 35 => (0, 1, 5)
  | 36 => (0, 2, 6)
  | 37 => (0, 8, 9)
  | 38 => (1, 2, 4)
  | 39 => (1, 3, 7)
  | 40 => (1, 5, 9)
  | 41 => (3, 5, 8)
  | 42 => (3, 6, 9)
  | 43 => (4, 5, 8)
  | 44 => (0, 3, 4)
  | 45 => (0, 4, 6)
  | 46 => (1, 5, 7)
  | 47 => (2, 3, 4)
  | 48 => (2, 5, 7)
  | 49 => (2, 6, 8)
  | 50 => (3, 5, 9)
  | 51 => (4, 5, 9)
  | 52 => (6, 7, 9)
  | _  => (6, 8, 9)

private theorem h10_balls_and_quad_cover_dec :
    (∀ i j : Fin 10, pointsP10_3_optimal i = pointsP10_3_optimal j → i = j) ∧
    (∀ k : Fin 54,
      0 < (h10KillerBalls54 k).1 ∧
      0 < (h10KillerBalls54 k).2.2 ∧
      (h10KillerTriples54 k).1 < (h10KillerTriples54 k).2.1 ∧
      (h10KillerTriples54 k).2.1 < (h10KillerTriples54 k).2.2 ∧
      (∀ i : Fin 10,
        (sqDist3Z (scalePt3Z (h10KillerBalls54 k).1 (pointsP10_3_optimal i))
          (h10KillerBalls54 k).2.1 < (h10KillerBalls54 k).2.2) ↔
        (i = (h10KillerTriples54 k).1 ∨ i = (h10KillerTriples54 k).2.1 ∨
         i = (h10KillerTriples54 k).2.2))) ∧
    (∀ a b c d : Fin 10, a < b → b < c → c < d →
      ∃ k ∈ (Finset.univ : Finset (Fin 54)),
        ((h10KillerTriples54 k).1 = a ∨ (h10KillerTriples54 k).1 = b ∨
         (h10KillerTriples54 k).1 = c ∨ (h10KillerTriples54 k).1 = d) ∧
        ((h10KillerTriples54 k).2.1 = a ∨ (h10KillerTriples54 k).2.1 = b ∨
         (h10KillerTriples54 k).2.1 = c ∨ (h10KillerTriples54 k).2.1 = d) ∧
        ((h10KillerTriples54 k).2.2 = a ∨ (h10KillerTriples54 k).2.2 = b ∨
         (h10KillerTriples54 k).2.2 = c ∨ (h10KillerTriples54 k).2.2 = d)) := by
  decide

/-- Proof of `CriticalThreeBallSpec` (complete continuous-ball resolution of `H_9 = 6` and
`H_{10} = 7`). -/
theorem critical_three_ball_proof : CriticalThreeBallSpec := by
  refine ⟨HuaKongLean.Core.Geometry.universal_three_ball_net_le_sub_three, ?_, ?_⟩
  · refine ⟨embedZ3ToR3_injective_of_injective h9_balls_and_quad_cover_dec.1, ?_⟩
    intro net hcard
    let compl : Finset (Fin 9) := Finset.univ \ net
    have hcompl_card : 4 ≤ compl.card := by
      dsimp [compl]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      omega
    obtain ⟨a, b, c, d, hab, hbc, hcd, ha, hb, hc, hd⟩ :=
      exists_ordered_four_of_card compl hcompl_card
    obtain ⟨k, _, ht1, ht2, ht3⟩ := h9_balls_and_quad_cover_dec.2.2 a b c d hab hbc hcd
    have hk := h9_balls_and_quad_cover_dec.2.1 k
    let D := (h9KillerBalls36 k).1
    let cZ := (h9KillerBalls36 k).2.1
    let M := (h9KillerBalls36 k).2.2
    let t := h9KillerTriples36 k
    let cR : ℝ × ℝ × ℝ := ((cZ.1 : ℝ) / (D : ℝ), (cZ.2.1 : ℝ) / (D : ℝ), (cZ.2.2 : ℝ) / (D : ℝ))
    let R2 : ℝ := (M : ℝ) / (D : ℝ) ^ 2
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hk.1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hk.2.1
    have hR2pos : 0 < R2 := div_pos hMpos (sq_pos_of_pos hDpos)
    refine ⟨cR, R2, t.1, t.2.1, t.2.2, hR2pos, hk.2.2.1, hk.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.1).mpr (Or.inl rfl))
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.2.1).mpr (Or.inr (Or.inl rfl)))
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.2.2).mpr (Or.inr (Or.inr rfl)))
    · intro j hj
      apply sqDist3_ge_of_sqDist3Z_ge hk.1
      intro hltZ
      have hj_in_abcd : j = a ∨ j = b ∨ j = c ∨ j = d := by
        rcases (hk.2.2.2.2 j).mp hltZ with hEq1 | hEq2 | hEq3
        · simpa [hEq1] using ht1
        · simpa [hEq2] using ht2
        · simpa [hEq3] using ht3
      have hj_compl : j ∈ compl := by
        rcases hj_in_abcd with rfl | rfl | rfl | rfl <;> assumption
      exact (Finset.mem_sdiff.mp hj_compl).2 hj
  · refine ⟨embedZ3ToR3_injective_of_injective h10_balls_and_quad_cover_dec.1, ?_⟩
    intro net hcard
    let compl : Finset (Fin 10) := Finset.univ \ net
    have hcompl_card : 4 ≤ compl.card := by
      dsimp [compl]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      omega
    obtain ⟨a, b, c, d, hab, hbc, hcd, ha, hb, hc, hd⟩ :=
      exists_ordered_four_of_card compl hcompl_card
    obtain ⟨k, _, ht1, ht2, ht3⟩ := h10_balls_and_quad_cover_dec.2.2 a b c d hab hbc hcd
    have hk := h10_balls_and_quad_cover_dec.2.1 k
    let D := (h10KillerBalls54 k).1
    let cZ := (h10KillerBalls54 k).2.1
    let M := (h10KillerBalls54 k).2.2
    let t := h10KillerTriples54 k
    let cR : ℝ × ℝ × ℝ := ((cZ.1 : ℝ) / (D : ℝ), (cZ.2.1 : ℝ) / (D : ℝ), (cZ.2.2 : ℝ) / (D : ℝ))
    let R2 : ℝ := (M : ℝ) / (D : ℝ) ^ 2
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hk.1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hk.2.1
    have hR2pos : 0 < R2 := div_pos hMpos (sq_pos_of_pos hDpos)
    refine ⟨cR, R2, t.1, t.2.1, t.2.2, hR2pos, hk.2.2.1, hk.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.1).mpr (Or.inl rfl))
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.2.1).mpr (Or.inr (Or.inl rfl)))
    · exact sqDist3_lt_of_sqDist3Z_lt hk.1 ((hk.2.2.2.2 t.2.2).mpr (Or.inr (Or.inr rfl)))
    · intro j hj
      apply sqDist3_ge_of_sqDist3Z_ge hk.1
      intro hltZ
      have hj_in_abcd : j = a ∨ j = b ∨ j = c ∨ j = d := by
        rcases (hk.2.2.2.2 j).mp hltZ with hEq1 | hEq2 | hEq3
        · simpa [hEq1] using ht1
        · simpa [hEq2] using ht2
        · simpa [hEq3] using ht3
      have hj_compl : j ∈ compl := by
        rcases hj_in_abcd with rfl | rfl | rfl | rfl <;> assumption
      exact (Finset.mem_sdiff.mp hj_compl).2 hj

/-! ### 3. Proof of `PrimalGapObstructionsSpec` (Open Problem 7.1 Two-Sided Obstructions) -/

private def obstructionQuad4Z2 (i : Fin 4) : ℤ × ℤ :=
  match (i : ℕ) with
  | 0 => (2, 4)
  | 1 => (6, 2)
  | 2 => (8, -1)
  | _ => (4, -5)

private theorem obstructionQuad4_eq_half (i : Fin 4) :
    ((obstructionQuad4 i).1 : ℝ) = ((obstructionQuad4Z2 i).1 : ℝ) / 2 ∧
    ((obstructionQuad4 i).2 : ℝ) = ((obstructionQuad4Z2 i).2 : ℝ) / 2 := by
  fin_cases i <;> norm_num [obstructionQuad4, obstructionQuad4Z2]

private def maskOfFinset4 (S : Finset (Fin 4)) : Fin 16 :=
  ⟨(if (0 : Fin 4) ∈ S then 1 else 0) +
   (if (1 : Fin 4) ∈ S then 2 else 0) +
   (if (2 : Fin 4) ∈ S then 4 else 0) +
   (if (3 : Fin 4) ∈ S then 8 else 0), by
    split_ifs <;> omega⟩

/-- Integer 6-tuples `(s, cxS, cyS, B, A, R)` (`s > 0, cxS ≤ 0, B > 0, A > 0, R > 0`) encoding all
`16` shattering left-anchored axis-parallel open ellipses on `obstructionQuad4`. -/
private def obstructionEllipse16 (m : Fin 16) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  match (m : ℕ) with
  |  0 => (1, 0, 20, 1, 1, 4)
  |  1 => (1, 0, 200, 1, 1, 38830)
  |  2 => (4, 0, 3, 1, 8, 1096)
  |  3 => (1, 0, 200, 2, 2, 79705)
  |  4 => (3, 0, -4, 1, 6, 726)
  |  5 => (26, -1235, -24, 1, 26, 2083705)
  |  6 => (5, 0, -3, 1, 5, 2245)
  |  7 => (1, 0, 200, 1, 1, 41253)
  |  8 => (1, 0, -4, 2, 2, 85)
  |  9 => (1, 0, -2, 2, 1, 66)
  | 10 => (1, 0, -1, 4, 10, 245)
  | 11 => (1, 0, 1, 1, 1, 60)
  | 12 => (1, 0, -200, 2, 2, 80505)
  | 13 => (1, 0, -33, 12, 2, 2849)
  | 14 => (1, 0, -200, 1, 1, 41230)
  | _  => (1, 0, -200, 1, 1, 41624)

private theorem shatter16_dec :
    ∀ S : Finset (Fin 4),
      0 < (obstructionEllipse16 (maskOfFinset4 S)).1 ∧
      (obstructionEllipse16 (maskOfFinset4 S)).2.1 ≤ 0 ∧
      0 < (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.1 ∧
      0 < (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.2.1 ∧
      0 < (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.2.2 ∧
      ∀ i : Fin 4,
        (((obstructionEllipse16 (maskOfFinset4 S)).1 * (obstructionQuad4Z2 i).1 -
            (obstructionEllipse16 (maskOfFinset4 S)).2.1) ^ 2 *
            (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.1 +
          ((obstructionEllipse16 (maskOfFinset4 S)).1 * (obstructionQuad4Z2 i).2 -
            (obstructionEllipse16 (maskOfFinset4 S)).2.2.1) ^ 2 *
            (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.2.1 <
          (obstructionEllipse16 (maskOfFinset4 S)).2.2.2.2.2) ↔
        i ∈ S := by
  decide

private theorem three_sided_rect_no_shatter_4 (P : Fin 4 → ℝ × ℝ) :
    ¬ ∀ S : Finset (Fin 4),
      ∃ xmax ymin ymax : ℝ,
        ∀ i : Fin 4,
          ((P i).1 < xmax ∧ ymin < (P i).2 ∧ (P i).2 < ymax) ↔ i ∈ S := by
  intro hshat
  let σx : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => (P i).1)
  let σy : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => (P i).2)
  have hx_mono : Monotone ((fun i : Fin 4 => (P i).1) ∘ σx) := Tuple.monotone_sort _
  have hy_mono : Monotone ((fun i : Fin 4 => (P i).2) ∘ σy) := Tuple.monotone_sort _
  let ix : Fin 4 := σx 3
  let iy₀ : Fin 4 := σy 0
  let iy₃ : Fin 4 := σy 3
  let S : Finset (Fin 4) := {ix, iy₀, iy₃}
  have hS_card : S.card ≤ 3 := by
    dsimp [S]
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  have hcompl_pos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    omega
  obtain ⟨imid, himid⟩ := Finset.card_pos.mp hcompl_pos
  have hnotS : imid ∉ S := (Finset.mem_sdiff.mp himid).2
  obtain ⟨xmax, ymin, ymax, hS_iff⟩ := hshat S
  have hix : (P ix).1 < xmax ∧ ymin < (P ix).2 ∧ (P ix).2 < ymax :=
    (hS_iff ix).mpr (by simp [S])
  have hiy₀ : (P iy₀).1 < xmax ∧ ymin < (P iy₀).2 ∧ (P iy₀).2 < ymax :=
    (hS_iff iy₀).mpr (by simp [S])
  have hiy₃ : (P iy₃).1 < xmax ∧ ymin < (P iy₃).2 ∧ (P iy₃).2 < ymax :=
    (hS_iff iy₃).mpr (by simp [S])
  have hx_le : (P imid).1 ≤ (P ix).1 := by
    have heq : imid = σx (σx.symm imid) := (σx.apply_symm_apply imid).symm
    rw [heq]
    exact hx_mono (Fin.le_last (σx.symm imid))
  have hy₀_le : (P iy₀).2 ≤ (P imid).2 := by
    have heq : imid = σy (σy.symm imid) := (σy.apply_symm_apply imid).symm
    rw [heq]
    exact hy_mono (Fin.zero_le (σy.symm imid))
  have hy₃_ge : (P imid).2 ≤ (P iy₃).2 := by
    have heq : imid = σy (σy.symm imid) := (σy.apply_symm_apply imid).symm
    rw [heq]
    exact hy_mono (Fin.le_last (σy.symm imid))
  exact hnotS ((hS_iff imid).mp ⟨by linarith, by linarith, by linarith⟩)

/-- Proof of `PrimalGapObstructionsSpec` (Clifford-torus `S³` radial deficit, two-lens
disconnection, universal `VCdim ≤ 3` ceiling of `3`-sided rectangles, and `16`-subset left-anchored
ellipse shattering). -/
theorem primal_gap_obstructions_proof : PrimalGapObstructionsSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β cx cy hαβ hcxy
    have hid : 1 - (α * cx + β * cy) = ((α - cx) ^ 2 + (β - cy) ^ 2) / 2 := by
      nlinarith [hαβ, hcxy]
    refine ⟨hid, ?_⟩
    intro hne
    rcases hne with h1 | h2
    · have hpos : 0 < (α - cx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      have hnn : 0 ≤ (β - cy) ^ 2 := sq_nonneg (β - cy)
      linarith
    · have hnn : 0 ≤ (α - cx) ^ 2 := sq_nonneg (α - cx)
      have hpos : 0 < (β - cy) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
      linarith
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro x hx hlt
    have hpos : 0 < (x + 1) ^ 2 := by positivity
    linarith
  · refine ⟨?_, three_sided_rect_no_shatter_4, ?_, by decide, ?_⟩
    · intro i
      fin_cases i <;> norm_num [obstructionQuad4]
    · rintro ⟨xmax, ymin, ymax, h0, h2, hnot1⟩
      exact hnot1 ⟨by linarith, by linarith, by linarith⟩
    · intro S
      have hdec := shatter16_dec S
      let e := obstructionEllipse16 (maskOfFinset4 S)
      let s : ℝ := (e.1 : ℝ)
      let cxS : ℝ := (e.2.1 : ℝ)
      let cyS : ℝ := (e.2.2.1 : ℝ)
      let B : ℝ := (e.2.2.2.1 : ℝ)
      let A : ℝ := (e.2.2.2.2.1 : ℝ)
      let R : ℝ := (e.2.2.2.2.2 : ℝ)
      have hs : 0 < s := by dsimp [s, e]; exact_mod_cast hdec.1
      have hcxS : cxS ≤ 0 := by dsimp [cxS, e]; exact_mod_cast hdec.2.1
      have hB : 0 < B := by dsimp [B, e]; exact_mod_cast hdec.2.2.1
      have hA : 0 < A := by dsimp [A, e]; exact_mod_cast hdec.2.2.2.1
      have hR : 0 < R := by dsimp [R, e]; exact_mod_cast hdec.2.2.2.2.1
      let cx : ℝ := cxS / (2 * s)
      let cy : ℝ := cyS / (2 * s)
      let a2 : ℝ := R / (4 * s ^ 2 * B)
      let b2 : ℝ := R / (4 * s ^ 2 * A)
      have hcx : cx ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcxS (by positivity)
      have ha2 : 0 < a2 := by positivity
      have hb2 : 0 < b2 := by positivity
      refine ⟨cx, cy, a2, b2, hcx, ha2, hb2, ?_⟩
      intro i
      have hq := obstructionQuad4_eq_half i
      let Xi : ℝ := ((obstructionQuad4Z2 i).1 : ℝ)
      let Yi : ℝ := ((obstructionQuad4Z2 i).2 : ℝ)
      have hK : 0 < 16 * s ^ 4 * A * B := by positivity
      have hid :
          (16 * s ^ 4 * A * B) *
              (((((obstructionQuad4 i).1 : ℝ) - cx) ^ 2 * b2 +
                (((obstructionQuad4 i).2 : ℝ) - cy) ^ 2 * a2) - a2 * b2) =
            R * (((s * Xi - cxS) ^ 2 * B + (s * Yi - cyS) ^ 2 * A) - R) := by
        rw [hq.1, hq.2]
        dsimp [cx, cy, a2, b2, Xi, Yi]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hA0 : A ≠ 0 := ne_of_gt hA
        have hB0 : B ≠ 0 := ne_of_gt hB
        field_simp [hs0, hA0, hB0]
        ring
      have hiffZ := hdec.2.2.2.2.2 i
      let lhsZ : ℤ :=
        (e.1 * (obstructionQuad4Z2 i).1 - e.2.1) ^ 2 * e.2.2.2.1 +
          (e.1 * (obstructionQuad4Z2 i).2 - e.2.2.1) ^ 2 * e.2.2.2.2.1
      have hlhsR : ((lhsZ : ℤ) : ℝ) = (s * Xi - cxS) ^ 2 * B + (s * Yi - cyS) ^ 2 * A := by
        dsimp [lhsZ, s, cxS, cyS, B, A, Xi, Yi]
        push_cast
        ring
      constructor
      · intro hltR
        have hneg :
            (16 * s ^ 4 * A * B) *
              (((((obstructionQuad4 i).1 : ℝ) - cx) ^ 2 * b2 +
                (((obstructionQuad4 i).2 : ℝ) - cy) ^ 2 * a2) - a2 * b2) < 0 :=
          mul_neg_of_pos_of_neg hK (sub_neg.mpr hltR)
        rw [hid, ← hlhsR] at hneg
        have hsub_neg : ((lhsZ : ℤ) : ℝ) - R < 0 := by nlinarith
        have hlt_cast : ((lhsZ : ℤ) : ℝ) < (e.2.2.2.2.2 : ℝ) := sub_neg.mp hsub_neg
        have hltZ : lhsZ < e.2.2.2.2.2 := by exact_mod_cast hlt_cast
        exact hiffZ.mp hltZ
      · intro hmem
        have hltZ : lhsZ < e.2.2.2.2.2 := hiffZ.mpr hmem
        have hlt_cast : ((lhsZ : ℤ) : ℝ) < R := by dsimp [R]; exact_mod_cast hltZ
        have hprod_neg : R * (((lhsZ : ℤ) : ℝ) - R) < 0 :=
          mul_neg_of_pos_of_neg hR (sub_neg.mpr hlt_cast)
        rw [hlhsR, ← hid] at hprod_neg
        nlinarith

end HuaKongLean.Campaigns.Ball3DEpsNet
