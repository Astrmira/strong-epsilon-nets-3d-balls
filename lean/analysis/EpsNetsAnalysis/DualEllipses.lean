/-
  定理 32.1b 完整实数分析形式化模块：`EpsNetsAnalysis.DualEllipses`
  完整证明平面 `c`-胖轴平行开椭圆族的对偶 ε-网双分支紧下界：
  1. 组合核心（Pach–Tardos Lemma 2.1）：在四元字母表深度 `d = m + 1` 的双尺度树 `DualNode m` 上，
     通过无坏兄弟组剪枝与纤维错位双射（Fiberwise Derangement Bijection）证明：任何补集 `I` 若不含全集度数 `≥ r` 的完整超边，
     必满足 `2 * |I| ≤ 3 * (r - 1) * 4^m`；
  2. 几何同构核心（Base-32 真空护城河嵌入）：映射 `{0,1,2,3} ↦ {2,8,14,20}` 将 `DualNode m` 单射嵌入 `SemiAxisEllipse2 ℝ`，
     每颗椭圆均为 `32^(m+1)`-胖开椭圆，且在见证点集上 100% 精确复现 `DualNode m` 的关联超边；
  3. 全参数连续双分支下界主定理（`cfat_dual_net_lower_bound`）：对一切实数 `c ≥ 1` 与 `0 < ε ≤ 1/32`，
     通过自适应选取深度 `d` 并拼接互不相交平移副本，构造非空有限 `c`-胖开椭圆族 `F`，使得任意对偶 ε-网 `N ⊆ F`
     （无论采用严格阈值还是标准闭阈值 `≥ ε|F|`）均满足：
       `(1 / 72) * min (1 + log c) (log (1 / ε)) ≤ ε * N.card`。
-/
module

public import EpsNets3D.FatEllipseWeakNet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Real
open scoped BigOperators Classical

/-! ### 1. 对偶 ε-网定义（涵盖严格重覆盖阈值与标准闭重覆盖阈值） -/

/-- 严格重覆盖阈值下的对偶 ε-网：平面上凡被 `F` 中严格多于 `ε|F|` 个范围覆盖的点，均被 `N` 命中 -/
def DualNetStrict {ρ : Type} (contains : ρ → ℝ × ℝ → Prop) (ε : ℝ) (F N : Finset ρ) : Prop :=
  N ⊆ F ∧ ∀ x : ℝ × ℝ, ε * (F.card : ℝ) < ((F.filter (fun E => contains E x)).card : ℝ) →
    ∃ E ∈ N, contains E x

/-- 标准非严格阈值下的对偶 ε-网：平面上凡被 `F` 中至少 `ε|F|` 个范围覆盖的点，均被 `N` 命中 -/
def DualNetAtLeast {ρ : Type} (contains : ρ → ℝ × ℝ → Prop) (ε : ℝ) (F N : Finset ρ) : Prop :=
  N ⊆ F ∧ ∀ x : ℝ × ℝ, ε * (F.card : ℝ) ≤ ((F.filter (fun E => contains E x)).card : ℝ) →
    ∃ E ∈ N, contains E x

theorem DualNetAtLeast.toStrict {ρ : Type} {contains : ρ → ℝ × ℝ → Prop} {ε : ℝ} {F N : Finset ρ}
    (h : DualNetAtLeast contains ε F N) : DualNetStrict contains ε F N :=
  ⟨h.1, fun x hx => h.2 x hx.le⟩

/-! ### 2. `Fin 4` 上的错位双射（Derangement on Missing Set `|M| ≠ 1`） -/

/-- 四布尔参数版错位双射内核：保持 `false` 位不动，将 `true` 位（当个数不为 1 时）在自身内部无不动点轮换 -/
private def fin4DerangeAux (m0 m1 m2 m3 : Bool) : Fin 4 → Fin 4 :=
  let cnt := (if m0 then 1 else 0) + (if m1 then 1 else 0) + (if m2 then 1 else 0) + (if m3 then 1 else 0)
  if cnt = 0 ∨ cnt = 1 then
    id
  else if cnt = 4 then
    fun x => match x with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  else if cnt = 2 then
    if m0 && m1 then fun x => match x with | 0 => 1 | 1 => 0 | y => y
    else if m0 && m2 then fun x => match x with | 0 => 2 | 2 => 0 | y => y
    else if m0 && m3 then fun x => match x with | 0 => 3 | 3 => 0 | y => y
    else if m1 && m2 then fun x => match x with | 1 => 2 | 2 => 1 | y => y
    else if m1 && m3 then fun x => match x with | 1 => 3 | 3 => 1 | y => y
    else fun x => match x with | 2 => 3 | 3 => 2 | y => y
  else
    if !m0 then fun x => match x with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
    else if !m1 then fun x => match x with | 1 => 1 | 0 => 2 | 2 => 3 | 3 => 0
    else if !m2 then fun x => match x with | 2 => 2 | 0 => 1 | 1 => 3 | 3 => 0
    else fun x => match x with | 3 => 3 | 0 => 1 | 1 => 2 | 2 => 0

private def fin4Derange (miss : Fin 4 → Bool) : Fin 4 → Fin 4 :=
  fin4DerangeAux (miss 0) (miss 1) (miss 2) (miss 3)

private theorem fin4DerangeAux_ok (m0 m1 m2 m3 : Bool)
    (h_ne1 : (if m0 then 1 else 0) + (if m1 then 1 else 0) +
             (if m2 then 1 else 0) + (if m3 then 1 else 0) ≠ 1) :
    (∀ a b : Fin 4, fin4DerangeAux m0 m1 m2 m3 a = fin4DerangeAux m0 m1 m2 m3 b → a = b) ∧
    (fin4DerangeAux m0 m1 m2 m3 0 = 0 ↔ m0 = false) ∧
    (fin4DerangeAux m0 m1 m2 m3 1 = 1 ↔ m1 = false) ∧
    (fin4DerangeAux m0 m1 m2 m3 2 = 2 ↔ m2 = false) ∧
    (fin4DerangeAux m0 m1 m2 m3 3 = 3 ↔ m3 = false) := by
  revert h_ne1
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> decide

/-- 有限布尔穷举验证 `fin4Derange` 的双射性与不动点充要刻画 -/
private theorem fin4Derange_spec (miss : Fin 4 → Bool)
    (h_ne1 : ((univ : Finset (Fin 4)).filter (fun a => miss a = true)).card ≠ 1) :
    Function.Bijective (fin4Derange miss) ∧
    (∀ a : Fin 4, fin4Derange miss a = a ↔ miss a = false) := by
  have h_card_eq : ((univ : Finset (Fin 4)).filter (fun a => miss a = true)).card =
      (if miss 0 then 1 else 0) + (if miss 1 then 1 else 0) +
      (if miss 2 then 1 else 0) + (if miss 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  rw [h_card_eq] at h_ne1
  obtain ⟨hinj, h0, h1, h2, h3⟩ := fin4DerangeAux_ok (miss 0) (miss 1) (miss 2) (miss 3) h_ne1
  have hinj' : Function.Injective (fin4Derange miss) := hinj
  refine ⟨⟨hinj', Finite.injective_iff_surjective.mp hinj'⟩, fun a => ?_⟩
  match a with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨_ + 4, ha⟩ => omega

/-! ### 3. Pach–Tardos 双尺度对偶矩形树 `DualNode m`（深度 `d = m + 1`）与 Lemma 2.1 -/

/-- 深度 `d = m + 1` 的四叉对偶树节点：层号 `k ∈ {0, ..., m + 1}` 与 `m` 位四元自由坐标串 `s : Fin m → Fin 4` -/
abbrev DualNode (m : ℕ) := Fin (m + 2) × (Fin m → Fin 4)

/-- 节点 `(k, s)` 的横轴四元前缀（长度 `k.1`） -/
def nodeU {m : ℕ} (k : Fin (m + 2)) (s : Fin m → Fin 4) (i : Fin k.1) : Fin 4 :=
  if h : i.1 < m then s ⟨i.1, h⟩ else 0

/-- 节点 `(k, s)` 的纵轴四元前缀（长度 `m + 1 - k.1`），自动满足 `1 ≤ k ≤ m` 时的末位耦合 `u_{k-1} = v_{d-k-1} = s(k-1)` -/
def nodeV {m : ℕ} (k : Fin (m + 2)) (s : Fin m → Fin 4) (j : Fin (m + 1 - k.1)) : Fin 4 :=
  if h : j.1 < m then s ⟨m - 1 - j.1, by omega⟩ else 0

/-- 组合包含谓词：叶对 `(wx, wy) ∈ [4]^(m+1) × [4]^(m+1)` 分别以 `nodeU` 和 `nodeV` 为前缀 -/
def nodeCovers {m : ℕ} (nd : DualNode m) (wx wy : Fin (m + 1) → Fin 4) : Prop :=
  (∀ i : Fin nd.1.1, wx ⟨i.1, by omega⟩ = nodeU nd.1 nd.2 i) ∧
  (∀ j : Fin (m + 1 - nd.1.1), wy ⟨j.1, by omega⟩ = nodeV nd.1 nd.2 j)

/-- 在向量 `s : Fin m → Fin 4` 的第 `t` 位写入 `a` -/
private def updateCoord {m : ℕ} (s : Fin m → Fin 4) (t : Fin m) (a : Fin 4) (i : Fin m) : Fin 4 :=
  if i = t then a else s i

@[simp] private theorem updateCoord_same {m : ℕ} (s : Fin m → Fin 4) (t : Fin m) (a : Fin 4) :
    updateCoord s t a t = a := by simp [updateCoord]

@[simp] private theorem updateCoord_other {m : ℕ} (s : Fin m → Fin 4) (t i : Fin m) (a : Fin 4) (h : i ≠ t) :
    updateCoord s t a i = s i := by simp [updateCoord, h]

private theorem updateCoord_idem {m : ℕ} (s : Fin m → Fin 4) (t : Fin m) (a b : Fin 4) :
    updateCoord (updateCoord s t a) t b = updateCoord s t b := by
  funext i; by_cases h : i = t <;> simp [updateCoord, h]

private theorem updateCoord_self {m : ℕ} (s : Fin m → Fin 4) (t : Fin m) :
    updateCoord s t (s t) = s := by
  funext i; by_cases h : i = t <;> simp [updateCoord, h]

/-- 无坏兄弟组条件：对每个内部层 `1 ≤ k ≤ m`（记 `t = k - 1 ∈ Fin m`）与任意固定基底 `s`，
    四个兄弟节点中不在 `I'` 内的元素个数不能恰为 `1`（即不会出现 3 个在 `I'`、1 个不在 `I'`） -/
private def NoBadSiblings {m : ℕ} (I' : Finset (DualNode m)) : Prop :=
  ∀ (t : Fin m) (s : Fin m → Fin 4),
    ((univ : Finset (Fin 4)).filter (fun a => (⟨t.1 + 1, by omega⟩, updateCoord s t a) ∉ I')).card ≠ 1

/-- 从任意子集 `I ⊆ DualNode m` 剪除每个 3-满兄弟组中最小下标的一个兄弟，得到无坏兄弟组子集 `I' ⊆ I` 且 `2 |I| ≤ 3 |I'|` -/
private theorem prune_bad_siblings {m : ℕ} (I : Finset (DualNode m)) :
    ∃ I' : Finset (DualNode m), I' ⊆ I ∧ NoBadSiblings I' ∧ 2 * I.card ≤ 3 * I'.card := by
  classical
  -- 若内部节点 `(k, s)` 所在兄弟组恰有 3 个在 `I` 中，且 `s t` 是这 3 个兄弟中值最小的 `Fin 4` 元素，则将其删去
  let dropPred (nd : DualNode m) : Prop :=
    ∃ h : 1 ≤ nd.1.1 ∧ nd.1.1 ≤ m,
      let t : Fin m := ⟨nd.1.1 - 1, by omega⟩
      let sibIn := (univ : Finset (Fin 4)).filter (fun a => (nd.1, updateCoord nd.2 t a) ∈ I)
      sibIn.card = 3 ∧ ∀ b ∈ sibIn, nd.2 t ≤ b
  let I' := I.filter (fun nd => ¬ dropPred nd)
  refine ⟨I', filter_subset _ _, ?_, ?_⟩
  · -- 验证 I' 中任何兄弟组在 I' 内的个数只能是 0, 1, 2, 4（绝不会是 3），故不在 I' 内的个数绝不为 1！
    intro t s
    have ht_lt : t.1 < m := t.2
    let k : Fin (m + 2) := ⟨t.1 + 1, by omega⟩
    let sibI := (univ : Finset (Fin 4)).filter (fun a => (k, updateCoord s t a) ∈ I)
    let sibI' := (univ : Finset (Fin 4)).filter (fun a => (k, updateCoord s t a) ∈ I')
    let missI' := (univ : Finset (Fin 4)).filter (fun a => (k, updateCoord s t a) ∉ I')
    have h_compl : sibI'.card + missI'.card = 4 := by
      dsimp only [sibI', missI']
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h_each : ∀ a ∈ (univ : Finset (Fin 4)),
          (if (k, updateCoord s t a) ∈ I' then 1 else 0) +
          (if (k, updateCoord s t a) ∉ I' then 1 else 0) = 1 := by
        intro a _; by_cases h : (k, updateCoord s t a) ∈ I' <;> simp [h]
      rw [Finset.sum_congr rfl h_each]; simp
    change missI'.card ≠ 1
    suffices h_not3 : sibI'.card ≠ 3 by omega
    by_cases h3 : sibI.card = 3
    · -- 原兄弟组有 3 个在 I 中：取其最小元 a_min，它被删去，其余 2 个保留，故 sibI'.card = 2 ≠ 3
      have hne : sibI.Nonempty := Finset.card_pos.mp (by omega)
      let amin := sibI.min' hne
      have hamin_in : amin ∈ sibI := Finset.min'_mem sibI hne
      have hamin_drop : (k, updateCoord s t amin) ∉ I' := by
        simp only [I', mem_filter, not_and, not_not]
        intro _
        refine ⟨⟨by dsimp [k]; omega, by dsimp [k]; omega⟩, ?_⟩
        dsimp only [k]
        have ht_eq : (⟨t.1 + 1 - 1, by omega⟩ : Fin m) = t := Fin.ext (Nat.add_sub_cancel _ _)
        rw [ht_eq]
        have h_upd_eq : sibI = (univ : Finset (Fin 4)).filter
            (fun a => (⟨t.1 + 1, by omega⟩, updateCoord (updateCoord s t amin) t a) ∈ I) := by
          ext a; simp only [sibI, k, mem_filter, mem_univ, true_and, updateCoord_idem]
        rw [← h_upd_eq]
        exact ⟨h3, fun b hb => by rw [updateCoord_same]; exact Finset.min'_le sibI b hb⟩
      have h_sub : sibI' ⊆ sibI.erase amin := by
        intro a ha
        have haI : a ∈ sibI := by
          simp only [sibI, sibI', I', mem_filter, mem_univ, true_and] at ha ⊢
          exact ha.1
        have hne_min : a ≠ amin := by
          intro heq; subst heq
          simp only [sibI', mem_filter, mem_univ, true_and] at ha
          exact hamin_drop ha
        exact mem_erase.mpr ⟨hne_min, haI⟩
      have h_le2 : sibI'.card ≤ 2 := by
        calc sibI'.card ≤ (sibI.erase amin).card := card_le_card h_sub
          _ = sibI.card - 1 := card_erase_of_mem hamin_in
          _ = 2 := by omega
      omega
    · -- 原兄弟组在 I 中的个数 ≠ 3：没有任何元素满足 dropPred，故 sibI' = sibI，基数亦 ≠ 3！
      have h_eq : sibI' = sibI := by
        ext a
        simp only [sibI', sibI, I', mem_filter, mem_univ, true_and]
        constructor
        · exact And.left
        · intro haI
          refine ⟨haI, ?_⟩
          rintro ⟨_, h_cnt3, _⟩
          dsimp only [k] at h_cnt3
          have ht_eq : (⟨t.1 + 1 - 1, by omega⟩ : Fin m) = t := Fin.ext (Nat.add_sub_cancel _ _)
          rw [ht_eq] at h_cnt3
          have h_upd_eq : sibI = (univ : Finset (Fin 4)).filter
              (fun b => (⟨t.1 + 1, by omega⟩, updateCoord (updateCoord s t a) t b) ∈ I) := by
            ext b; simp only [sibI, k, mem_filter, mem_univ, true_and, updateCoord_idem]
          rw [← h_upd_eq] at h_cnt3
          exact h3 h_cnt3
      rw [h_eq]; exact h3
  · -- 证明 `2 * I.card ≤ 3 * I'.card`：每个被删节点 `(k, s)` 都唯一定位到同一兄弟组中另外 2 个未被删的 `I'` 节点！
    let dropped := I.filter (fun nd => dropPred nd)
    have h_part : I'.card + dropped.card = I.card := by
      dsimp only [I', dropped]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h_each : ∀ x ∈ I, (if ¬ dropPred x then 1 else 0) + (if dropPred x then 1 else 0) = 1 := by
        intro x _; by_cases h : dropPred x <;> simp [h]
      rw [Finset.sum_congr rfl h_each]; simp
    -- 对每个被删元素 d ∈ dropped，其所在兄弟组至少有 2 个元素留在 I' 中，且不同 d 的兄弟组互不相交！
    suffices h_drop_bound : 2 * dropped.card ≤ I'.card by omega
    -- 将每个 y ∈ I' 映射到它所属兄弟组中可能存在的唯一被删最小兄弟 `parent y`
    have h_parent : ∀ nd ∈ dropped,
        ((I'.filter (fun y => y.1 = nd.1 ∧ ∃ h : 1 ≤ nd.1.1 ∧ nd.1.1 ≤ m,
          updateCoord y.2 ⟨nd.1.1 - 1, by omega⟩ (nd.2 ⟨nd.1.1 - 1, by omega⟩) = nd.2)).card) ≥ 2 := by
      intro nd hnd
      have hm := mem_filter.mp hnd
      have hnd_I : nd ∈ I := hm.1
      obtain ⟨h_valid, h3, hmin⟩ := hm.2
      let t : Fin m := ⟨nd.1.1 - 1, by omega⟩
      let sibIn := (univ : Finset (Fin 4)).filter (fun a => (nd.1, updateCoord nd.2 t a) ∈ I)
      have h_self_in : nd.2 t ∈ sibIn := by
        simp only [sibIn, mem_filter, mem_univ, true_and, updateCoord_self]; exact hnd_I
      let rest := sibIn.erase (nd.2 t)
      have h_rest_card : rest.card = 2 := by
        rw [card_erase_of_mem h_self_in]; exact Nat.sub_eq_of_eq_add (by dsimp [sibIn] at h3 ⊢; omega)
      -- 映射 a ∈ rest ↦ (nd.1, updateCoord nd.2 t a) 单射落入上述过滤集！
      let emb (a : Fin 4) : DualNode m := (nd.1, updateCoord nd.2 t a)
      have h_img_sub : rest.image emb ⊆ I'.filter (fun y => y.1 = nd.1 ∧ ∃ h : 1 ≤ nd.1.1 ∧ nd.1.1 ≤ m,
          updateCoord y.2 ⟨nd.1.1 - 1, by omega⟩ (nd.2 ⟨nd.1.1 - 1, by omega⟩) = nd.2) := by
        intro y hy
        obtain ⟨a, ha_rest, rfl⟩ := mem_image.mp hy
        obtain ⟨ha_ne, ha_sib⟩ := mem_erase.mp ha_rest
        have ha_I : (nd.1, updateCoord nd.2 t a) ∈ I := (mem_filter.mp ha_sib).2
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨ha_I, ?_⟩, rfl, h_valid, ?_⟩
        · rintro ⟨_, _, hmin_a⟩
          dsimp only [emb] at hmin_a
          have h_le : a ≤ nd.2 t := by
            have h_mem_self : nd.2 t ∈ (univ : Finset (Fin 4)).filter
                (fun b => (nd.1, updateCoord (updateCoord nd.2 t a) t b) ∈ I) := by
              simp only [mem_filter, mem_univ, true_and, updateCoord_idem, updateCoord_self]
              exact hnd_I
            have := hmin_a (nd.2 t) h_mem_self
            simpa [t, updateCoord_same] using this
          have h_ge : nd.2 t ≤ a := hmin a ha_sib
          exact ha_ne (le_antisymm h_le h_ge)
        · dsimp only [emb, t]; rw [updateCoord_idem, updateCoord_self]
      have h_inj : Set.InjOn emb rest := by
        intro a _ b _ hab
        have h2 := congrArg Prod.snd hab
        have h_at := congrFun h2 t
        simpa [emb, updateCoord_same] using h_at
      calc 2 = rest.card := h_rest_card.symm
        _ = (rest.image emb).card := (card_image_of_injOn h_inj).symm
        _ ≤ _ := card_le_card h_img_sub
    -- 不同 dropped 元素的纤维两两不交！
    let fib (nd : DualNode m) := I'.filter (fun y => y.1 = nd.1 ∧ ∃ h : 1 ≤ nd.1.1 ∧ nd.1.1 ≤ m,
        updateCoord y.2 ⟨nd.1.1 - 1, by omega⟩ (nd.2 ⟨nd.1.1 - 1, by omega⟩) = nd.2)
    have h_disj : (dropped : Set (DualNode m)).PairwiseDisjoint fib := by
      intro d1 hd1 d2 hd2 hne
      change Disjoint (fib d1) (fib d2)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨_, hk1, h1_b, hu1⟩ := mem_filter.mp hy1
      obtain ⟨_, hk2, _, hu2⟩ := mem_filter.mp hy2
      have hk_eq : d1.1 = d2.1 := hk1.symm.trans hk2
      let t : Fin m := ⟨d1.1.1 - 1, by omega⟩
      -- d1 与 d2 在同一层且同一兄弟组，均满足最小元性质，故必相等！
      have hm1 := mem_filter.mp (show d1 ∈ dropped from hd1)
      have hm2 := mem_filter.mp (show d2 ∈ dropped from hd2)
      have hd1_I : d1 ∈ I := hm1.1
      have hd2_I : d2 ∈ I := hm2.1
      obtain ⟨_, _, hmin1⟩ := hm1.2
      obtain ⟨_, _, hmin2⟩ := hm2.2
      have hk_val_eq : d1.1.1 = d2.1.1 := congrArg Fin.val hk_eq
      have ht2_eq : (⟨d2.1.1 - 1, by omega⟩ : Fin m) = t := by
        apply Fin.ext; change d2.1.1 - 1 = d1.1.1 - 1; omega
      have h_base : ∀ i : Fin m, i ≠ t → d1.2 i = d2.2 i := by
        intro i hi
        have e1 : y.2 i = d1.2 i := by
          have := congrFun hu1 i; simpa [t, updateCoord_other _ _ _ _ hi] using this
        have hi2 : i ≠ ⟨d2.1.1 - 1, by omega⟩ := fun h => hi (h.trans ht2_eq)
        have e2 : y.2 i = d2.2 i := by
          have := congrFun hu2 i; simpa [updateCoord_other _ _ _ _ hi2] using this
        exact e1.symm.trans e2
      have hd2_as_upd : d2 = (d1.1, updateCoord d1.2 t (d2.2 t)) := by
        refine Prod.ext hk_eq.symm (funext fun i => ?_)
        by_cases hit : i = t
        · subst hit; simp [updateCoord_same]
        · simp [updateCoord_other _ _ _ _ hit, (h_base i hit).symm]
      have hd1_as_upd : d1 = (d2.1, updateCoord d2.2 ⟨d2.1.1 - 1, by omega⟩ (d1.2 t)) := by
        refine Prod.ext hk_eq (funext fun i => ?_)
        rw [ht2_eq]
        by_cases hit : i = t
        · subst hit; simp [updateCoord_same]
        · simp [updateCoord_other _ _ _ _ hit, h_base i hit]
      have h_le12 : d1.2 t ≤ d2.2 t := by
        apply hmin1 (d2.2 t)
        simp only [mem_filter, mem_univ, true_and]
        rw [← hd2_as_upd]; exact hd2_I
      have h_le21 : d2.2 ⟨d2.1.1 - 1, by omega⟩ ≤ d1.2 t := by
        apply hmin2 (d1.2 t)
        simp only [mem_filter, mem_univ, true_and]
        rw [← hd1_as_upd]; exact hd1_I
      rw [ht2_eq] at h_le21
      have h_eq_t : d1.2 t = d2.2 t := le_antisymm h_le12 h_le21
      apply hne
      rw [hd2_as_upd, ← h_eq_t, updateCoord_self]
    have h_union_sub : dropped.biUnion fib ⊆ I' := by
      intro y hy
      obtain ⟨_, _, hy_f⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hy_f).1
    calc 2 * dropped.card = ∑ _d ∈ dropped, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ d ∈ dropped, (fib d).card := sum_le_sum h_parent
      _ = (dropped.biUnion fib).card := (card_biUnion h_disj).symm
      _ ≤ I'.card := card_le_card h_union_sub

/-- 纤维错位逐步演化：前 `step` 位已完成错位变换，后 `m - step` 位保持种子 `z` -/
private def evolveSeed {m : ℕ} (I' : Finset (DualNode m)) :
    (step : ℕ) → (step ≤ m) → (Fin m → Fin 4) → (Fin m → Fin 4)
  | 0, _, z => z
  | step + 1, hle, z =>
    let cur := evolveSeed I' step (by omega) z
    let t : Fin m := ⟨step, by omega⟩
    let miss : Fin 4 → Bool := fun a => decide ((⟨step + 1, by omega⟩, updateCoord cur t a) ∉ I')
    updateCoord cur t (fin4Derange miss (cur t))

/-- `evolveSeed` 在第 `step` 步之后不改动下标 `≥ step` 的坐标，也不再改动下标 `< step` 的已定坐标 -/
private theorem evolveSeed_ge {m : ℕ} (I' : Finset (DualNode m)) (step : ℕ) (hle : step ≤ m)
    (z : Fin m → Fin 4) (i : Fin m) (hi : step ≤ i.1) :
    evolveSeed I' step hle z i = z i := by
  induction step with
  | zero => rfl
  | succ st ih =>
    simp only [evolveSeed]
    have hne : i ≠ ⟨st, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [updateCoord_other _ _ _ _ hne]
    exact ih (by omega) (by omega)

private theorem evolveSeed_lt_freeze {m : ℕ} (I' : Finset (DualNode m))
    (s1 s2 : ℕ) (h12 : s1 ≤ s2) (h2 : s2 ≤ m) (z : Fin m → Fin 4) (i : Fin m) (hi : i.1 < s1) :
    evolveSeed I' s2 h2 z i = evolveSeed I' s1 (le_trans h12 h2) z i := by
  induction h12 with
  | refl => rfl
  | @step k h1k ih =>
    have h1k_le : s1 ≤ k := h1k
    simp only [evolveSeed]
    have hne : i ≠ ⟨k, by omega⟩ := fun h => by
      have hv : i.1 = k := by simpa using congrArg Fin.val h
      omega
    rw [updateCoord_other _ _ _ _ hne]
    exact ih (by omega)

/-- 当 `I'` 无坏兄弟组时，每一步 `evolveSeed I' step` 都是 `Fin m → Fin 4` 上的严格双射！ -/
private theorem evolveSeed_bijective {m : ℕ} (I' : Finset (DualNode m)) (h_nobad : NoBadSiblings I')
    (step : ℕ) (hle : step ≤ m) :
    Function.Bijective (evolveSeed I' step hle) := by
  induction step with
  | zero => exact Function.bijective_id
  | succ st ih =>
    have ih_bij := ih (by omega)
    -- 单步算子 `stepOp cur := updateCoord cur t (fin4Derange miss (cur t))` 是单射（从而在有限集上双射）
    let t : Fin m := ⟨st, by omega⟩
    let stepOp (cur : Fin m → Fin 4) : Fin m → Fin 4 :=
      let miss : Fin 4 → Bool := fun a => decide ((⟨st + 1, by omega⟩, updateCoord cur t a) ∉ I')
      updateCoord cur t (fin4Derange miss (cur t))
    have h_step_inj : Function.Injective stepOp := by
      intro c1 c2 heq
      have h_other : ∀ i : Fin m, i ≠ t → c1 i = c2 i := by
        intro i hi
        have := congrFun heq i
        simpa [stepOp, updateCoord_other _ _ _ _ hi] using this
      have h_upd_eq : ∀ a : Fin 4, updateCoord c1 t a = updateCoord c2 t a := by
        intro a; funext i
        by_cases hit : i = t
        · subst hit; simp [updateCoord_same]
        · simp [updateCoord_other _ _ _ _ hit, h_other i hit]
      let miss1 : Fin 4 → Bool := fun a => decide ((⟨st + 1, by omega⟩, updateCoord c1 t a) ∉ I')
      let miss2 : Fin 4 → Bool := fun a => decide ((⟨st + 1, by omega⟩, updateCoord c2 t a) ∉ I')
      have h_miss_eq : miss1 = miss2 := by funext a; simp only [miss1, miss2, h_upd_eq]
      have h_card_ne1 : ((univ : Finset (Fin 4)).filter (fun a => miss1 a = true)).card ≠ 1 := by
        have h_f : ((univ : Finset (Fin 4)).filter (fun a => miss1 a = true)) =
            ((univ : Finset (Fin 4)).filter (fun a => (⟨t.1 + 1, by omega⟩, updateCoord c1 t a) ∉ I')) := by
          ext a; simp [miss1, t]
        rw [h_f]; exact h_nobad t c1
      have h_der_bij := (fin4Derange_spec miss1 h_card_ne1).1
      have h_at_t : fin4Derange miss1 (c1 t) = fin4Derange miss1 (c2 t) := by
        have := congrFun heq t
        dsimp only [stepOp] at this
        change updateCoord c1 t (fin4Derange miss1 (c1 t)) t =
               updateCoord c2 t (fin4Derange miss2 (c2 t)) t at this
        rw [updateCoord_same, updateCoord_same, ← h_miss_eq] at this
        exact this
      have hc_t : c1 t = c2 t := h_der_bij.1 h_at_t
      funext i
      by_cases hit : i = t
      · subst hit; exact hc_t
      · exact h_other i hit
    have h_step_bij : Function.Bijective stepOp := ⟨h_step_inj, Finite.injective_iff_surjective.mp h_step_inj⟩
    exact h_step_bij.comp ih_bij

/-- 种子 `z` 生成的自适应见证横串 `wx(z)` 与纵串 `wy(z)` -/
private def witnessWX {m : ℕ} (I' : Finset (DualNode m)) (z : Fin m → Fin 4) (i : Fin (m + 1)) : Fin 4 :=
  let xEnd := evolveSeed I' m (le_refl m) z
  if h : i.1 < m then xEnd ⟨i.1, h⟩
  else if (⟨m + 1, by omega⟩, xEnd) ∈ I' then 0 else 1

private def witnessWY {m : ℕ} (I' : Finset (DualNode m)) (z : Fin m → Fin 4) (j : Fin (m + 1)) : Fin 4 :=
  if h : j.1 < m then z ⟨m - 1 - j.1, by omega⟩
  else if (⟨0, by omega⟩, z) ∈ I' then 0 else 1

/-- **纤维错位双射核心覆盖等价引理**：
    当 `I'` 无坏兄弟组时，全集节点 `(k, s)` 覆盖见证叶对 `(witnessWX I' z, witnessWY I' z)`
    **当且仅当** `(k, s) ∈ I'` 且 `s = evolveSeed I' (min k.1 m) _ z`！ -/
private theorem witness_cover_iff {m : ℕ} (I' : Finset (DualNode m)) (h_nobad : NoBadSiblings I')
    (nd : DualNode m) (z : Fin m → Fin 4) :
    nodeCovers nd (witnessWX I' z) (witnessWY I' z) ↔
      (nd ∈ I' ∧ nd.2 = evolveSeed I' (Nat.min nd.1.1 m) (Nat.min_le_right _ _) z) := by
  rcases nd with ⟨k, s⟩
  unfold nodeCovers
  dsimp only
  have hk_bound : k.1 < m + 2 := k.2
  let xEnd := evolveSeed I' m (le_refl m) z
  by_cases hk0 : k.1 = 0
  · -- 边界层 k = 0：min k m = 0，evolveSeed 0 z = z
    have hk_eq : k = (0 : Fin (m + 2)) := Fin.ext hk0
    rw [hk_eq]
    have h0_min : Nat.min (0 : Fin (m + 2)).1 m = 0 := by simp
    have h_ev0 : evolveSeed I' (Nat.min (0 : Fin (m + 2)).1 m) (Nat.min_le_right _ _) z = z := by
      have h_irrel : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (p1 : n1 ≤ m) (p2 : n2 ≤ m),
          evolveSeed I' n1 p1 z = evolveSeed I' n2 p2 z := by
        intro n1 n2 hn p1 p2; subst hn; rfl
      rw [h_irrel _ 0 h0_min _ (Nat.zero_le m)]
      rfl
    rw [h_ev0]
    constructor
    · rintro ⟨_, hv⟩
      have hs_eq : s = z := by
        funext t
        have ht_lt : t.1 < m := t.2
        let j : Fin (m + 1 - 0) := ⟨m - 1 - t.1, by omega⟩
        have hj := hv j
        have hjm : j.1 < m := by dsimp [j]; omega
        simp only [witnessWY, nodeV, hjm, ↓reduceDIte] at hj
        have h_idx : (⟨m - 1 - j.1, by omega⟩ : Fin m) = t := Fin.ext (by dsimp [j]; omega)
        simpa [h_idx] using hj.symm
      subst hs_eq
      have hm_end := hv ⟨m, by omega⟩
      simp only [witnessWY, nodeV, lt_irrefl, ↓reduceDIte] at hm_end
      by_cases h_in : ((0 : Fin (m + 2)), s) ∈ I'
      · exact ⟨h_in, rfl⟩
      · have h_nin : (⟨0, by omega⟩, s) ∉ I' := h_in
        simp only [h_nin, ↓reduceIte] at hm_end
        exact absurd hm_end (by decide)
    · rintro ⟨h_in, rfl⟩
      refine ⟨fun i => Fin.elim0 i, fun j => ?_⟩
      have hj_lt : j.1 < m + 1 - 0 := j.2
      by_cases hjm : j.1 < m
      · simp only [witnessWY, nodeV, hjm, ↓reduceDIte]
      · simp only [witnessWY, nodeV, hjm, ↓reduceDIte]
        have h_in' : (⟨0, by omega⟩, s) ∈ I' := h_in
        simp only [h_in', ↓reduceIte]
  · by_cases hkm : k.1 ≤ m
    · -- 内部层 1 ≤ k ≤ m：记 st = k.1 - 1 < m，cur = evolveSeed I' st z
      have h_min : Nat.min k.1 m = k.1 := Nat.min_eq_left hkm
      let st := k.1 - 1
      have hst_eq : st + 1 = k.1 := by dsimp [st]; omega
      have hst_lt : st < m := by omega
      let t : Fin m := ⟨st, hst_lt⟩
      let cur := evolveSeed I' st (by omega) z
      let miss : Fin 4 → Bool := fun a => decide ((⟨st + 1, by omega⟩, updateCoord cur t a) ∉ I')
      have hk_st : k = ⟨st + 1, by omega⟩ := Fin.ext hst_eq.symm
      have h_card_ne1 : ((univ : Finset (Fin 4)).filter (fun a => miss a = true)).card ≠ 1 := by
        have hf : ((univ : Finset (Fin 4)).filter (fun a => miss a = true)) =
            ((univ : Finset (Fin 4)).filter (fun a => (⟨t.1 + 1, by omega⟩, updateCoord cur t a) ∉ I')) := by
          ext a; simp [miss, t]
        rw [hf]; exact h_nobad t cur
      have h_der_fix := (fin4Derange_spec miss h_card_ne1).2
      have h_cur_t : cur t = z t := evolveSeed_ge I' st (by omega) z t (le_refl st)
      -- evolveSeed I' k.1 z 恰为 updateCoord cur t (fin4Derange miss (cur t))
      have h_ev_k : evolveSeed I' (Nat.min k.1 m) (Nat.min_le_right _ _) z =
          updateCoord cur t (fin4Derange miss (cur t)) := by
        have hk1 : Nat.min k.1 m = st + 1 := by omega
        have h_irrel : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (p1 : n1 ≤ m) (p2 : n2 ≤ m),
            evolveSeed I' n1 p1 z = evolveSeed I' n2 p2 z := by
          intro n1 n2 hn p1 p2; subst hn; rfl
        rw [h_irrel _ (st + 1) hk1 _ (by omega)]
        rfl
      constructor
      · rintro ⟨hu, hv⟩
        -- 1) 对 i < st：由 hu 得 s i = cur i
        have hs_lt : ∀ i : Fin m, i.1 < st → s i = cur i := by
          intro i hi
          have hu_i := hu ⟨i.1, by omega⟩
          have him : i.1 < m := i.2
          simp only [witnessWX, nodeU, him, ↓reduceDIte] at hu_i
          have h_fr := evolveSeed_lt_freeze I' st m (by omega) (le_refl m) z i hi
          change xEnd i = s i at hu_i
          rw [← hu_i]; exact h_fr
        -- 2) 对 i > st：由 hv 在 j = m - 1 - i < m - k.1 处得 s i = z i = cur i
        have hs_gt : ∀ i : Fin m, st < i.1 → s i = cur i := by
          intro i hi
          have hi_lt : i.1 < m := i.2
          have hj_lt : m - 1 - i.1 < m + 1 - k.1 := by omega
          have hv_j := hv ⟨m - 1 - i.1, hj_lt⟩
          have hjm : m - 1 - i.1 < m := by omega
          simp only [witnessWY, nodeV, hjm, ↓reduceDIte] at hv_j
          have h_idx : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rw [h_idx] at hv_j
          have h_ge := evolveSeed_ge I' st (by omega) z i (by omega)
          change s i = evolveSeed I' st _ z i
          rw [h_ge, hv_j]
        -- 3) 在 t = st 处：由 hv 末位 j = m - k.1 = m - 1 - st 得 s t = z t = cur t；
        --    同时由 hu 末位 i = st 得 s t = xEnd t = fin4Derange miss (cur t)！
        have hs_t_z : s t = cur t := by
          have hv_last := hv ⟨m - 1 - st, by omega⟩
          have hjm : m - 1 - st < m := by omega
          simp only [witnessWY, nodeV, hjm, ↓reduceDIte] at hv_last
          have h_idx : (⟨m - 1 - (m - 1 - st), by omega⟩ : Fin m) = t := Fin.ext (by dsimp [t]; omega)
          rw [h_idx] at hv_last
          rw [← hv_last, h_cur_t]
        have hs_t_x : s t = fin4Derange miss (cur t) := by
          have hu_last := hu ⟨st, by omega⟩
          simp only [witnessWX, nodeU, hst_lt, ↓reduceDIte] at hu_last
          have h_fr := evolveSeed_lt_freeze I' (st + 1) m (by omega) (le_refl m) z t (by dsimp [t]; omega)
          have h_step : evolveSeed I' (st + 1) (by omega) z t = fin4Derange miss (cur t) := by
            simp only [evolveSeed]; exact updateCoord_same cur t _
          change xEnd t = s t at hu_last
          rw [← hu_last]
          exact h_fr.trans h_step
        have h_fix : fin4Derange miss (cur t) = cur t := hs_t_x.symm.trans hs_t_z
        have h_miss_false : miss (cur t) = false := (h_der_fix (cur t)).mp h_fix
        have hs_eq_cur : s = cur := by
          funext i
          by_cases hlt : i.1 < st
          · exact hs_lt i hlt
          · by_cases hgt : st < i.1
            · exact hs_gt i hgt
            · have hit : i = t := Fin.ext (by dsimp [t]; omega)
              subst hit; exact hs_t_z
        have h_in_I' : (k, s) ∈ I' := by
          dsimp only [miss] at h_miss_false
          rw [decide_eq_false_iff_not, not_not] at h_miss_false
          rw [hk_st, hs_eq_cur, ← updateCoord_self cur t]
          exact h_miss_false
        refine ⟨h_in_I', ?_⟩
        rw [h_ev_k, h_fix, updateCoord_self, hs_eq_cur]
      · rintro ⟨h_in_I', hs_eq⟩
        rw [h_ev_k] at hs_eq
        have h_st_val : s t = fin4Derange miss (cur t) := by
          rw [hs_eq, updateCoord_same]
        have h_miss_st : miss (s t) = false := by
          dsimp only [miss]
          rw [decide_eq_false_iff_not, not_not]
          have h_upd : updateCoord cur t (s t) = s := by
            rw [h_st_val, ← hs_eq]
          rw [← hk_st, h_upd]; exact h_in_I'
        have h_der_st : fin4Derange miss (s t) = s t := (h_der_fix (s t)).mpr h_miss_st
        have h_der_bij := (fin4Derange_spec miss h_card_ne1).1
        have h_st_eq_cur : s t = cur t := h_der_bij.1 (h_der_st.trans h_st_val)
        have hs_cur : s = cur := by
          rw [hs_eq, ← h_st_val, h_st_eq_cur, updateCoord_self]
        refine ⟨fun i => ?_, fun j => ?_⟩
        · have hi_lt_k : i.1 < k.1 := i.2
          have him : i.1 < m := by omega
          simp only [witnessWX, nodeU, him, ↓reduceDIte]
          have h_fr := evolveSeed_lt_freeze I' (st + 1) m (by omega) (le_refl m) z ⟨i.1, him⟩ (by dsimp; omega)
          change xEnd ⟨i.1, him⟩ = s ⟨i.1, him⟩
          rw [show xEnd ⟨i.1, him⟩ = evolveSeed I' (st + 1) (by omega) z ⟨i.1, him⟩ from h_fr]
          simp only [evolveSeed]
          change updateCoord cur t (fin4Derange miss (cur t)) ⟨i.1, him⟩ = s ⟨i.1, him⟩
          rw [← h_st_val, h_st_eq_cur, updateCoord_self, hs_cur]
        · have hj_lt : j.1 < m + 1 - k.1 := j.2
          have hjm : j.1 < m := by omega
          simp only [witnessWY, nodeV, hjm, ↓reduceDIte]
          have h_ge := evolveSeed_ge I' st (by omega) z ⟨m - 1 - j.1, by omega⟩ (by dsimp; omega)
          rw [hs_cur]; exact h_ge.symm
    · -- 顶层 k = m + 1：min k m = m，evolveSeed m z = xEnd
      have hk_val : k.1 = m + 1 := by omega
      let km1 : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self _⟩
      have hk_eq : k = km1 := Fin.ext hk_val
      rw [hk_eq]
      dsimp only [km1]
      have h_min : Nat.min (m + 1) m = m := Nat.min_eq_right (by omega)
      have h_ev_m : evolveSeed I' (Nat.min (m + 1) m) (Nat.min_le_right _ _) z = xEnd := by
        have h_irrel : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (p1 : n1 ≤ m) (p2 : n2 ≤ m),
            evolveSeed I' n1 p1 z = evolveSeed I' n2 p2 z := by
          intro n1 n2 hn p1 p2; subst hn; rfl
        exact h_irrel _ m h_min _ (le_refl m)
      rw [h_ev_m]
      constructor
      · rintro ⟨hu, _⟩
        have hs_eq : s = xEnd := by
          funext i
          have hi_lt : i.1 < m := i.2
          have hui := hu ⟨i.1, by omega⟩
          simp only [witnessWX, nodeU, i.2, ↓reduceDIte] at hui
          exact hui.symm
        subst hs_eq
        have hu_end := hu ⟨m, by omega⟩
        simp only [witnessWX, nodeU, lt_irrefl, ↓reduceDIte] at hu_end
        by_cases h_in : (⟨m + 1, Nat.lt_succ_self _⟩, xEnd) ∈ I'
        · exact ⟨h_in, rfl⟩
        · change (if (⟨m + 1, Nat.lt_succ_self _⟩, xEnd) ∈ I' then (0 : Fin 4) else 1) = 0 at hu_end
          simp [h_in] at hu_end
      · rintro ⟨h_in, rfl⟩
        refine ⟨fun i => ?_, fun j => Fin.elim0 (⟨j.1, by have := j.2; omega⟩ : Fin 0)⟩
        have hi_lt : i.1 < m + 1 := i.2
        by_cases him : i.1 < m
        · simp only [witnessWX, nodeU, him, ↓reduceDIte]; rfl
        · simp only [witnessWX, nodeU, him, ↓reduceDIte]
          change (if (⟨m + 1, Nat.lt_succ_self _⟩, xEnd) ∈ I' then (0 : Fin 4) else 1) = 0
          simp [h_in]

/-- **Pach–Tardos 引理 2.1（完整组合核定理）**：
    对任意 `m ≥ 0`（深度 `d = m + 1`）、`r ≥ 1` 及子集 `I ⊆ DualNode m`：
    若 `2 * I.card > 3 * (r - 1) * 4^m`，则**必存在**见证叶对 `(wx, wy) ∈ [4]^(m+1) × [4]^(m+1)`，使得：
    1. 全集 `DualNode m` 中覆盖 `(wx, wy)` 的节点数 `≥ r`；且
    2. 全集 `DualNode m` 中覆盖 `(wx, wy)` 的**所有**节点全部属于 `I`！ -/
theorem pach_tardos_lemma_2_1 (m r : ℕ) (hr : 1 ≤ r) (I : Finset (DualNode m))
    (h_large : 3 * (r - 1) * (4 ^ m) < 2 * I.card) :
    ∃ wx wy : Fin (m + 1) → Fin 4,
      r ≤ ((univ : Finset (DualNode m)).filter (fun nd => nodeCovers nd wx wy)).card ∧
      ((univ : Finset (DualNode m)).filter (fun nd => nodeCovers nd wx wy)) ⊆ I := by
  classical
  obtain ⟨I', hI'_sub, h_nobad, h_card_rel⟩ := prune_bad_siblings I
  have hI'_gt : (r - 1) * (4 ^ m) < I'.card := by nlinarith only [h_large, h_card_rel]
  let H_of (z : Fin m → Fin 4) : Finset (DualNode m) :=
    (univ : Finset (DualNode m)).filter (fun nd => nodeCovers nd (witnessWX I' z) (witnessWY I' z))
  have h_sub_I' : ∀ z, H_of z ⊆ I' := by
    intro z nd hnd
    have hcov := (mem_filter.mp hnd).2
    exact ((witness_cover_iff I' h_nobad nd z).mp hcov).1
  have h_every_hit : ∀ nd ∈ I', 1 ≤ ((univ : Finset (Fin m → Fin 4)).filter (fun z => nd ∈ H_of z)).card := by
    intro nd hnd
    have h_bij := evolveSeed_bijective I' h_nobad (Nat.min nd.1.1 m) (Nat.min_le_right _ _)
    obtain ⟨z, hz⟩ := h_bij.2 nd.2
    apply Finset.card_pos.mpr
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    exact (witness_cover_iff I' h_nobad nd z).mpr ⟨hnd, hz.symm⟩
  have h_sum_ge : I'.card ≤ ∑ z : (Fin m → Fin 4), (H_of z).card := by
    have h_filt : ∀ z, H_of z = I'.filter (fun nd => nd ∈ H_of z) := by
      intro z; ext nd; simp only [mem_filter]
      exact ⟨fun h => ⟨h_sub_I' z h, h⟩, And.right⟩
    calc I'.card = ∑ _nd ∈ I', 1 := by simp
      _ ≤ ∑ nd ∈ I', ((univ : Finset (Fin m → Fin 4)).filter (fun z => nd ∈ H_of z)).card :=
        sum_le_sum h_every_hit
      _ = ∑ z ∈ (univ : Finset (Fin m → Fin 4)), (I'.filter (fun nd => nd ∈ H_of z)).card := by
        simp only [card_filter]; exact sum_comm
      _ = ∑ z : (Fin m → Fin 4), (H_of z).card := by
        apply sum_congr rfl; intro z _; rw [← h_filt z]
  have h_seed_card : (univ : Finset (Fin m → Fin 4)).card = 4 ^ m := by
    simp [Fintype.card_pi]
  by_contra h_no_witness
  have h_each_le : ∀ z ∈ (univ : Finset (Fin m → Fin 4)), (H_of z).card ≤ r - 1 := by
    intro z _
    have h_not_r : ¬ (r ≤ (H_of z).card) := fun hr_le =>
      h_no_witness ⟨witnessWX I' z, witnessWY I' z, hr_le, (h_sub_I' z).trans hI'_sub⟩
    omega
  have h_sum_le : (∑ z : (Fin m → Fin 4), (H_of z).card) ≤ (r - 1) * (4 ^ m) := by
    calc (∑ z : (Fin m → Fin 4), (H_of z).card) ≤ ∑ _z ∈ (univ : Finset (Fin m → Fin 4)), (r - 1) :=
        sum_le_sum h_each_le
      _ = (r - 1) * (4 ^ m) := by simp [h_seed_card, Nat.mul_comm]
  omega

/-! ### 4. Base-32 多尺度护城河实平面椭圆几何同构 -/

/-- 四元数字的 Base-32 护城河编码：`{0, 1, 2, 3} ↦ {2, 8, 14, 20}` -/
private def phi32 (a : Fin 4) : ℝ := 2 + 6 * (a.1 : ℝ)

private theorem phi32_bounds (a : Fin 4) : 2 ≤ phi32 a ∧ phi32 a ≤ 20 := by
  unfold phi32
  have hle : (a.1 : ℝ) ≤ 3 := by exact_mod_cast (show a.1 ≤ 3 by omega)
  have hge : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

private theorem phi32_sep {a b : Fin 4} (hne : a ≠ b) : 6 ≤ |phi32 a - phi32 b| := by
  unfold phi32
  have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have h1 : (a.1 : ℝ) + 1 ≤ b.1 := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h1 : (b.1 : ℝ) + 1 ≤ a.1 := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- 带中心尾偏移 `(11/31) * 32^(-L)` 的三十二进制小数递推定义 -/
private def b32Point : (L : ℕ) → (Fin L → Fin 4) → ℝ
  | 0, _ => 11 / 31
  | L + 1, u => (phi32 (u 0) + b32Point L (fun i => u i.succ)) / 32

private theorem b32Point_bounds (L : ℕ) (u : Fin L → Fin 4) :
    2 / 31 ≤ b32Point L u ∧ b32Point L u ≤ 20 / 31 := by
  induction L with
  | zero => unfold b32Point; constructor <;> norm_num
  | succ L ih =>
    unfold b32Point
    obtain ⟨p1, p2⟩ := phi32_bounds (u 0)
    obtain ⟨q1, q2⟩ := ih (fun i => u i.succ)
    exact ⟨by linarith, by linarith⟩

private theorem b32Point_prefix_match :
    ∀ (k L : ℕ) (hkL : k ≤ L) (w : Fin L → Fin 4) (u : Fin k → Fin 4),
      (∀ i : Fin k, w ⟨i.1, by omega⟩ = u i) →
      |b32Point L w - b32Point k u| ≤ (9 / 31) * ((1 / 32 : ℝ) ^ k)
  | 0, L, _, w, u, _ => by
    have h0 : b32Point 0 u = 11 / 31 := rfl
    obtain ⟨b1, b2⟩ := b32Point_bounds L w
    rw [h0, pow_zero, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | k + 1, 0, hkL, _, _, _ => absurd hkL (by omega)
  | k + 1, L + 1, hkL, w, u, h_eq => by
    unfold b32Point
    have h0 : w 0 = u 0 := h_eq 0
    have h_tail : ∀ i : Fin k, w (Fin.succ ⟨i.1, by omega⟩) = u i.succ := by
      intro i
      have := h_eq i.succ
      simpa using this
    have ih := b32Point_prefix_match k L (by omega) (fun j => w j.succ) (fun j => u j.succ) h_tail
    have h_diff : (phi32 (w 0) + b32Point L (fun j => w j.succ)) / 32 -
        (phi32 (u 0) + b32Point k (fun j => u j.succ)) / 32 =
        (b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ)) / 32 := by
      rw [h0]; ring
    rw [h_diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), pow_succ]
    linarith

private theorem b32Point_prefix_mismatch :
    ∀ (k L : ℕ) (hkL : k ≤ L) (w : Fin L → Fin 4) (u : Fin k → Fin 4),
      ¬ (∀ i : Fin k, w ⟨i.1, by omega⟩ = u i) →
      5 * ((1 / 32 : ℝ) ^ k) ≤ |b32Point L w - b32Point k u|
  | 0, _, _, _, _, h_not => False.elim (h_not (fun i => Fin.elim0 i))
  | k + 1, 0, hkL, _, _, _ => absurd hkL (by omega)
  | k + 1, L + 1, hkL, w, u, h_not => by
    unfold b32Point
    by_cases h0 : w 0 = u 0
    · have h_tail_not : ¬ (∀ i : Fin k, (fun j : Fin L => w j.succ) ⟨i.1, by omega⟩ = u i.succ) := by
        intro h_all; apply h_not; intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact h_all j
      have ih := b32Point_prefix_mismatch k L (by omega) (fun j => w j.succ) (fun j => u j.succ) h_tail_not
      have h_diff : (phi32 (w 0) + b32Point L (fun j => w j.succ)) / 32 -
          (phi32 (u 0) + b32Point k (fun j => u j.succ)) / 32 =
          (b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ)) / 32 := by
        rw [h0]; ring
      rw [h_diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), pow_succ]
      linarith
    · have h_sep := phi32_sep h0
      obtain ⟨w1, w2⟩ := b32Point_bounds L (fun j => w j.succ)
      obtain ⟨u1, u2⟩ := b32Point_bounds k (fun j => u j.succ)
      have h_tail_le : |b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h_num : 5 ≤ |(phi32 (w 0) - phi32 (u 0)) +
          (b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ))| := by
        have h_tri := abs_sub_abs_le_abs_sub (phi32 (w 0) - phi32 (u 0))
          (-(b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ)))
        rw [abs_neg, sub_neg_eq_add] at h_tri
        linarith
      have h_diff : (phi32 (w 0) + b32Point L (fun j => w j.succ)) / 32 -
          (phi32 (u 0) + b32Point k (fun j => u j.succ)) / 32 =
          ((phi32 (w 0) - phi32 (u 0)) +
           (b32Point L (fun j => w j.succ) - b32Point k (fun j => u j.succ))) / 32 := by ring
      have h_pow_le : (1 / 32 : ℝ) ^ (k + 1) ≤ (1 / 32 : ℝ) := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 32)
          (by norm_num : (1 / 32 : ℝ) ≤ 1) (show 1 ≤ k + 1 by omega)
      rw [h_diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      linarith

private theorem b32Point_injective (L : ℕ) : Function.Injective (b32Point L) := by
  intro u1 u2 heq
  by_contra hne
  have h_not : ¬ (∀ i : Fin L, u1 ⟨i.1, i.2⟩ = u2 i) := fun hall => hne (funext hall)
  have hm := b32Point_prefix_mismatch L L (le_refl L) u1 u2 h_not
  rw [heq, sub_self, abs_zero] at hm
  have hpos : (0 : ℝ) < 5 * ((1 / 32 : ℝ) ^ L) := by positivity
  linarith

/-- 第 `t` 个平移副本上节点 `nd : DualNode m` 对应的实平面轴平行开椭圆 -/
private def shiftedNodeEllipse (m t : ℕ) (nd : DualNode m) : SemiAxisEllipse2 ℝ :=
  { cx := 10 * (t : ℝ) + b32Point nd.1.1 (nodeU nd.1 nd.2)
    cy := b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)
    a  := (1 / 32 : ℝ) ^ nd.1.1
    b  := (1 / 32 : ℝ) ^ (m + 1 - nd.1.1)
    a_pos := by positivity
    b_pos := by positivity }

/-- 第 `t` 个平移副本上叶对 `(wx, wy)` 对应的实平面见证点 -/
private def shiftedWitnessPt (m t : ℕ) (wx wy : Fin (m + 1) → Fin 4) : ℝ × ℝ :=
  (10 * (t : ℝ) + b32Point (m + 1) wx, b32Point (m + 1) wy)

/-- `shiftedNodeEllipse m` 关于 `(t, nd)` 是严格单射！ -/
private theorem shiftedNodeEllipse_injective (m : ℕ) :
    Function.Injective (fun p : ℕ × DualNode m => shiftedNodeEllipse m p.1 p.2) := by
  rintro ⟨t1, k1, s1⟩ ⟨t2, k2, s2⟩ heq
  have hcx : 10 * (t1 : ℝ) + b32Point k1.1 (nodeU k1 s1) =
             10 * (t2 : ℝ) + b32Point k2.1 (nodeU k2 s2) := congrArg SemiAxisEllipse2.cx heq
  have hcy : b32Point (m + 1 - k1.1) (nodeV k1 s1) =
             b32Point (m + 1 - k2.1) (nodeV k2 s2) := congrArg SemiAxisEllipse2.cy heq
  have ha : (1 / 32 : ℝ) ^ k1.1 = (1 / 32 : ℝ) ^ k2.1 := congrArg SemiAxisEllipse2.a heq
  -- 1) 由 cx 的整数部分间隔 10 且小数部分 ∈ (0, 1) 推出 t1 = t2
  obtain ⟨b1_lo, b1_hi⟩ := b32Point_bounds k1.1 (nodeU k1 s1)
  obtain ⟨b2_lo, b2_hi⟩ := b32Point_bounds k2.1 (nodeU k2 s2)
  have ht_eq : t1 = t2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t1 : ℝ) + 1 ≤ t2 := by exact_mod_cast hlt
      linarith
    · have : (t2 : ℝ) + 1 ≤ t1 := by exact_mod_cast hgt
      linarith
  subst ht_eq
  -- 2) 由 (1/32)^k1 = (1/32)^k2 严格单调性推出 k1 = k2
  have hk_val : k1.1 = k2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (1 / 32 : ℝ) ^ k2.1 < (1 / 32 : ℝ) ^ k1.1 :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
      linarith
    · have : (1 / 32 : ℝ) ^ k1.1 < (1 / 32 : ℝ) ^ k2.1 :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
      linarith
  have hk_eq : k1 = k2 := Fin.ext hk_val
  subst hk_eq
  -- 3) 由 b32Point 单射推出 nodeU, nodeV 相等，进而 s1 = s2
  have h_u_eq : nodeU k1 s1 = nodeU k1 s2 := b32Point_injective k1.1 (by linarith)
  have h_v_eq : nodeV k1 s1 = nodeV k1 s2 := b32Point_injective (m + 1 - k1.1) hcy
  have hs_eq : s1 = s2 := by
    funext i
    have hi_lt : i.1 < m := i.2
    have hk1_lt : k1.1 < m + 2 := k1.2
    by_cases hik : i.1 < k1.1
    · have := congrFun h_u_eq ⟨i.1, hik⟩
      simpa [nodeU, i.2] using this
    · have hj : m - 1 - i.1 < m + 1 - k1.1 := by omega
      have := congrFun h_v_eq ⟨m - 1 - i.1, hj⟩
      have hjm : m - 1 - i.1 < m := by omega
      simp only [nodeV, hjm, ↓reduceDIte] at this
      have h_idx : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simpa [h_idx] using this
  subst hs_eq; rfl

/-- `shiftedNodeEllipse m t nd` 的胖度严格受控于 `32^(m + 1)`，故对任何 `c ≥ 32^(m + 1)` 均为 `c`-胖开椭圆！ -/
private theorem shiftedNodeEllipse_isFat (m t : ℕ) (nd : DualNode m) {c : ℝ}
    (hc : (32 : ℝ) ^ (m + 1) ≤ c) :
    (shiftedNodeEllipse m t nd).isFat c := by
  unfold SemiAxisEllipse2.isFat shiftedNodeEllipse
  dsimp only
  have hk_bound : nd.1.1 < m + 2 := nd.1.2
  have h_prod1 : (1 / 32 : ℝ) ^ (m + 1 - nd.1.1) * (32 : ℝ) ^ (m + 1) = (32 : ℝ) ^ nd.1.1 := by
    have h_sp : (32 : ℝ) ^ (m + 1) = (32 : ℝ) ^ (m + 1 - nd.1.1) * (32 : ℝ) ^ nd.1.1 := by
      rw [← pow_add]; congr 1; omega
    rw [h_sp, ← mul_assoc, ← mul_pow]
    norm_num
  have h_prod2 : (1 / 32 : ℝ) ^ nd.1.1 * (32 : ℝ) ^ (m + 1) = (32 : ℝ) ^ (m + 1 - nd.1.1) := by
    have h_sp : (32 : ℝ) ^ (m + 1) = (32 : ℝ) ^ nd.1.1 * (32 : ℝ) ^ (m + 1 - nd.1.1) := by
      rw [← pow_add]; congr 1; omega
    rw [h_sp, ← mul_assoc, ← mul_pow]
    norm_num
  have ha_le1 : (1 / 32 : ℝ) ^ nd.1.1 ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hb_le1 : (1 / 32 : ℝ) ^ (m + 1 - nd.1.1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h32_k : (1 : ℝ) ≤ (32 : ℝ) ^ nd.1.1 := one_le_pow₀ (by norm_num)
  have h32_mk : (1 : ℝ) ≤ (32 : ℝ) ^ (m + 1 - nd.1.1) := one_le_pow₀ (by norm_num)
  constructor
  · calc (1 / 32 : ℝ) ^ nd.1.1 ≤ 1 := ha_le1
      _ ≤ (32 : ℝ) ^ nd.1.1 := h32_k
      _ = (32 : ℝ) ^ (m + 1) * (1 / 32 : ℝ) ^ (m + 1 - nd.1.1) := by rw [← h_prod1]; ring
      _ ≤ c * (1 / 32 : ℝ) ^ (m + 1 - nd.1.1) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
  · calc (1 / 32 : ℝ) ^ (m + 1 - nd.1.1) ≤ 1 := hb_le1
      _ ≤ (32 : ℝ) ^ (m + 1 - nd.1.1) := h32_mk
      _ = (32 : ℝ) ^ (m + 1) * (1 / 32 : ℝ) ^ nd.1.1 := by rw [← h_prod2]; ring
      _ ≤ c * (1 / 32 : ℝ) ^ nd.1.1 :=
        mul_le_mul_of_nonneg_right hc (by positivity)

/-- **Base-32 护城河跨副本几何包含充要引理**：
    第 `t'` 个副本中的椭圆 `shiftedNodeEllipse m t' nd` 包含第 `t` 个副本的见证点 `shiftedWitnessPt m t wx wy`
    **当且仅当** `t' = t` 且 `nodeCovers nd wx wy`！ -/
private theorem shiftedNodeEllipse_contains_iff (m t' t : ℕ) (nd : DualNode m)
    (wx wy : Fin (m + 1) → Fin 4) :
    (shiftedNodeEllipse m t' nd).contains (shiftedWitnessPt m t wx wy) ↔
      (t' = t ∧ nodeCovers nd wx wy) := by
  unfold SemiAxisEllipse2.contains shiftedNodeEllipse shiftedWitnessPt
  dsimp only
  let ax := (1 / 32 : ℝ) ^ nd.1.1
  let by_ := (1 / 32 : ℝ) ^ (m + 1 - nd.1.1)
  have hax_pos : 0 < ax := by dsimp [ax]; positivity
  have hby_pos : 0 < by_ := by dsimp [by_]; positivity
  have hax_le1 : ax ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  by_cases htt : t' = t
  · subst htt
    simp only [true_and, add_sub_add_left_eq_sub]
    constructor
    · intro h_in
      by_contra h_ncov
      unfold nodeCovers at h_ncov
      rw [not_and_or] at h_ncov
      rcases h_ncov with h_nx | h_ny
      · have h_mis := b32Point_prefix_mismatch nd.1.1 (m + 1) (by omega) wx (nodeU nd.1 nd.2) h_nx
        have h_div : 5 ≤ |b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)| / ax :=
          (le_div_iff₀ hax_pos).mpr h_mis
        have h_sq : 25 ≤ ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
                         ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) := by
          have ha_abs : |((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax)| =
              |b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)| / ax := by
            rw [abs_div, abs_of_pos hax_pos]
          have h_mul := mul_le_mul h_div h_div (by norm_num) (by positivity)
          rw [← ha_abs, abs_mul_abs_self] at h_mul
          linarith
        have hy_nn : 0 ≤ ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
                         ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) :=
          mul_self_nonneg _
        change ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
               ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) +
               ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
               ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) < 1 at h_in
        linarith
      · have h_mis := b32Point_prefix_mismatch (m + 1 - nd.1.1) (m + 1) (by omega) wy (nodeV nd.1 nd.2) h_ny
        have h_div : 5 ≤ |b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)| / by_ :=
          (le_div_iff₀ hby_pos).mpr h_mis
        have h_sq : 25 ≤ ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
                         ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) := by
          have ha_abs : |((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_)| =
              |b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)| / by_ := by
            rw [abs_div, abs_of_pos hby_pos]
          have h_mul := mul_le_mul h_div h_div (by norm_num) (by positivity)
          rw [← ha_abs, abs_mul_abs_self] at h_mul
          linarith
        have hx_nn : 0 ≤ ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
                         ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) :=
          mul_self_nonneg _
        change ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
               ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) +
               ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
               ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) < 1 at h_in
        linarith
    · rintro ⟨hx_cov, hy_cov⟩
      have hx_m := b32Point_prefix_match nd.1.1 (m + 1) (by omega) wx (nodeU nd.1 nd.2) hx_cov
      have hy_m := b32Point_prefix_match (m + 1 - nd.1.1) (m + 1) (by omega) wy (nodeV nd.1 nd.2) hy_cov
      have hx_div : |((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax)| ≤ 9 / 31 := by
        rw [abs_div, abs_of_pos hax_pos]
        exact (div_le_iff₀ hax_pos).mpr hx_m
      have hy_div : |((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_)| ≤ 9 / 31 := by
        rw [abs_div, abs_of_pos hby_pos]
        exact (div_le_iff₀ hby_pos).mpr hy_m
      have hx_sq : ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
                   ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) ≤ (9 / 31) * (9 / 31) := by
        have hm := mul_le_mul hx_div hx_div (abs_nonneg _) (by norm_num)
        rwa [abs_mul_abs_self] at hm
      have hy_sq : ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
                   ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) ≤ (9 / 31) * (9 / 31) := by
        have hm := mul_le_mul hy_div hy_div (abs_nonneg _) (by norm_num)
        rwa [abs_mul_abs_self] at hm
      change ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) *
             ((b32Point (m + 1) wx - b32Point nd.1.1 (nodeU nd.1 nd.2)) / ax) +
             ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
             ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) < 1
      linarith
  · simp only [htt, false_and, iff_false]
    intro h_in
    obtain ⟨w_lo, w_hi⟩ := b32Point_bounds (m + 1) wx
    obtain ⟨u_lo, u_hi⟩ := b32Point_bounds nd.1.1 (nodeU nd.1 nd.2)
    have h_dx : 9 ≤ |(10 * (t : ℝ) + b32Point (m + 1) wx) -
                      (10 * (t' : ℝ) + b32Point nd.1.1 (nodeU nd.1 nd.2))| := by
      rcases lt_or_gt_of_ne htt with hlt | hgt
      · have : (t' : ℝ) + 1 ≤ t := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (t : ℝ) + 1 ≤ t' := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    have h_div : 9 ≤ |((10 * (t : ℝ) + b32Point (m + 1) wx) -
                       (10 * (t' : ℝ) + b32Point nd.1.1 (nodeU nd.1 nd.2))) / ax| := by
      rw [abs_div, abs_of_pos hax_pos]
      exact (le_div_iff₀ hax_pos).mpr (by nlinarith)
    have h_sq := mul_le_mul h_div h_div (by norm_num) (abs_nonneg _)
    rw [abs_mul_abs_self] at h_sq
    have hy_nn := mul_self_nonneg ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_)
    change (((10 * (t : ℝ) + b32Point (m + 1) wx) - (10 * (t' : ℝ) + b32Point nd.1.1 (nodeU nd.1 nd.2))) / ax) *
           (((10 * (t : ℝ) + b32Point (m + 1) wx) - (10 * (t' : ℝ) + b32Point nd.1.1 (nodeU nd.1 nd.2))) / ax) +
           ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) *
           ((b32Point (m + 1) wy - b32Point (m + 1 - nd.1.1) (nodeV nd.1 nd.2)) / by_) < 1 at h_in
    linarith

/-! ### 5. 定理 32.1b 端到端全参数对偶 ε-网双分支下界主定理 -/

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h
    _ = 1 := Real.log_exp 1

private theorem exists_pow_bracket (base : ℝ) (hb : 1 < base) (X : ℝ) (hX : base ≤ X) :
    ∃ m : ℕ, base ^ (m + 1) ≤ X ∧ X < base ^ (m + 2) := by
  classical
  -- 由伯努利型线性下界 `1 + n * (base - 1) ≤ base ^ n` 知必存在指数超过 X
  have h_lin : ∀ n : ℕ, 1 + (n : ℝ) * (base - 1) ≤ base ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have hb0 : 0 ≤ base := by linarith
      have hd0 : 0 ≤ base - 1 := by linarith
      have hnd0 : 0 ≤ (n : ℝ) * (base - 1) := mul_nonneg (Nat.cast_nonneg n) hd0
      calc 1 + ((n : ℝ) + 1) * (base - 1)
          = (1 + (n : ℝ) * (base - 1)) * 1 + (base - 1) := by ring
        _ ≤ (1 + (n : ℝ) * (base - 1)) * base := by nlinarith only [hb, hd0, hnd0]
        _ ≤ base ^ n * base := mul_le_mul_of_nonneg_right ih hb0
        _ = base ^ (n + 1) := by rw [pow_succ]
  obtain ⟨N, hN⟩ := exists_nat_gt (X / (base - 1))
  have h_ex : ∃ d : ℕ, X < base ^ (d + 1) := by
    refine ⟨N, ?_⟩
    have h1 := (div_lt_iff₀ (by linarith : 0 < base - 1)).mp hN
    have h2 := h_lin (N + 1)
    push_cast at h2
    linarith
  let d := Nat.find h_ex
  have hd_gt : X < base ^ (d + 1) := Nat.find_spec h_ex
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_add, pow_one] at hd_gt
    linarith
  refine ⟨d - 1, ?_, ?_⟩
  · have h_prev : ¬ (X < base ^ ((d - 1) + 1)) := Nat.find_min h_ex (by omega)
    have h_eq : (d - 1) + 1 = d := by omega
    rw [h_eq] at h_prev ⊢
    exact not_lt.mp (by rw [← h_eq]; exact Nat.find_min h_ex (by omega))
  · have h_eq : (d - 1) + 2 = d + 1 := by omega
    rwa [h_eq]

private theorem single_copy_size_le_pow16 (m : ℕ) : (m + 2) * (4 ^ m) ≤ 16 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : m + 3 ≤ 2 * (m + 2) := by omega
    have h2 : (m + 3) * (4 * 4 ^ m) ≤ (2 * (m + 2)) * (4 * 4 ^ m) := Nat.mul_le_mul_right _ h1
    have h3 : 8 * ((m + 2) * 4 ^ m) ≤ 16 * ((m + 2) * 4 ^ m) := by omega
    have h4 : 16 * ((m + 2) * 4 ^ m) ≤ 16 * 16 ^ (m + 1) := Nat.mul_le_mul_left 16 ih
    calc (m + 1 + 2) * (4 ^ (m + 1))
        = (m + 3) * (4 * 4 ^ m) := by ring
      _ ≤ (2 * (m + 2)) * (4 * 4 ^ m) := h2
      _ = 8 * ((m + 2) * (4 ^ m)) := by ring
      _ ≤ 16 * ((m + 2) * (4 ^ m)) := h3
      _ ≤ 16 * (16 ^ (m + 1)) := h4
      _ = 16 ^ (m + 2) := by ring

/-- 实数 `X ≥ 2` 的严格下逼近整数 `T = ⌈X⌉₊ - 1`：同时满足 `1 ≤ T` 且 `X / 2 ≤ T < X` -/
private theorem exists_copy_count (X : ℝ) (hX : 2 ≤ X) :
    ∃ T : ℕ, 1 ≤ T ∧ X / 2 ≤ (T : ℝ) ∧ (T : ℝ) < X := by
  let K := Nat.ceil X
  have hK_ge2 : 2 ≤ K := by
    have : (1 : ℝ) < X := by linarith
    have hk : 1 < K := Nat.lt_ceil.mpr (by exact_mod_cast this)
    omega
  refine ⟨K - 1, by omega, ?_, ?_⟩
  · have h_le : X ≤ (K : ℝ) := Nat.le_ceil X
    have h_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
    rw [h_cast]
    linarith only [hX, h_le]
  · have h_lt : K - 1 < K := by omega
    exact not_le.mp (fun hle => not_le_of_gt h_lt (Nat.ceil_le.mpr hle))

/-- **定理 32.1b（`c`-胖轴平行开椭圆对偶 ε-网双分支紧下界主定理——严格阈值版）**：
    对一切实数 `c ≥ 1` 与 `0 < ε ≤ 1 / 32`，必存在由平面 `c`-胖轴平行开椭圆组成的非空有限集
    `F : Finset (SemiAxisEllipse2 ℝ)`，使得**任意**严格阈值对偶 ε-网 `N ⊆ F` 均满足：
      `(1 / 72) * min (1 + log c) (log (1 / ε)) ≤ ε * N.card`。 -/
theorem cfat_dual_net_lower_bound_strict (c ε : ℝ) (hc : 1 ≤ c) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 32) :
    ∃ F : Finset (SemiAxisEllipse2 ℝ),
      F.Nonempty ∧
      (∀ E ∈ F, E.isFat c) ∧
      (∀ N : Finset (SemiAxisEllipse2 ℝ), DualNetStrict SemiAxisEllipse2.contains ε F N →
        (1 / 72 : ℝ) * min (1 + Real.log c) (Real.log (1 / ε)) ≤ ε * (N.card : ℝ)) := by
  classical
  have hlog2 := log_two_le_one
  by_cases hc32 : c < 32
  · -- 分支 1（`1 ≤ c < 32`）：取 `T` 个互不相交单位圆盘（`1`-胖，从而 `c`-胖），每个圆心覆盖数为 `1 > ε T`！
    obtain ⟨T, hT1, hT_lo, hT_hi⟩ := exists_copy_count (1 / ε) (by
      have : (32 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
      linarith)
    let unitDisk (t : ℕ) : SemiAxisEllipse2 ℝ :=
      { cx := 10 * (t : ℝ), cy := 0, a := 1, b := 1, a_pos := by norm_num, b_pos := by norm_num }
    have h_disk_inj : Function.Injective unitDisk := by
      intro t1 t2 heq
      have hcx : 10 * (t1 : ℝ) = 10 * (t2 : ℝ) := congrArg SemiAxisEllipse2.cx heq
      exact_mod_cast (show (t1 : ℝ) = t2 by linarith)
    let F := (Finset.range T).image unitDisk
    have hF_card : F.card = T := by
      rw [card_image_of_injective _ h_disk_inj, card_range]
    refine ⟨F, ?_, ?_, ?_⟩
    · exact ⟨unitDisk 0, mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩
    · intro E hE
      obtain ⟨t, _, rfl⟩ := mem_image.mp hE
      unfold SemiAxisEllipse2.isFat unitDisk
      dsimp only
      exact ⟨by linarith, by linarith⟩
    · intro N hN
      -- 对每个 t < T，圆心 (10*t, 0) 恰被 unitDisk t 唯一覆盖（度数 1 > ε * T），故 unitDisk t ∈ N！
      have h_all_in : F ⊆ N := by
        intro E hE
        obtain ⟨t, ht_r, rfl⟩ := mem_image.mp hE
        let x : ℝ × ℝ := (10 * (t : ℝ), 0)
        have h_cover_eq : F.filter (fun D => D.contains x) = {unitDisk t} := by
          ext D
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hDF, hD_in⟩
            obtain ⟨t', _, rfl⟩ := mem_image.mp hDF
            unfold SemiAxisEllipse2.contains unitDisk at hD_in
            dsimp only [x] at hD_in
            have ht_eq : t' = t := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (t' : ℝ) + 1 ≤ t := by exact_mod_cast hlt
                nlinarith
              · have : (t : ℝ) + 1 ≤ t' := by exact_mod_cast hgt
                nlinarith
            rw [ht_eq]
          · rintro rfl
            refine ⟨hE, ?_⟩
            unfold SemiAxisEllipse2.contains unitDisk; dsimp [x]; norm_num
        have h_eps_lt1 : ε * (F.card : ℝ) < 1 := by
          rw [hF_card]
          exact (lt_div_iff₀' hε_pos).mp hT_hi
        have h_heavy : ε * (F.card : ℝ) < ((F.filter (fun D => D.contains x)).card : ℝ) := by
          rw [h_cover_eq, card_singleton, Nat.cast_one]; exact h_eps_lt1
        obtain ⟨D, hDN, hDx⟩ := hN.2 x h_heavy
        have hDF : D ∈ F.filter (fun D => D.contains x) := mem_filter.mpr ⟨hN.1 hDN, hDx⟩
        rw [h_cover_eq, mem_singleton] at hDF
        rwa [← hDF]
      have hN_ge : T ≤ N.card := by rw [← hF_card]; exact card_le_card h_all_in
      have h_eps_N : (1 / 2 : ℝ) ≤ ε * (N.card : ℝ) := by
        have h1 : (1 / 2 : ℝ) ≤ ε * (T : ℝ) := by
          have := mul_le_mul_of_nonneg_left hT_lo hε_pos.le
          field_simp [hε_pos.ne'] at this ⊢
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN_ge) hε_pos.le)
      have h_log_c : 1 + Real.log c ≤ 6 := by
        have h1 : Real.log c ≤ Real.log 32 := Real.log_le_log (by linarith) hc32.le
        have h32 : Real.log 32 = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      have h_min_le : min (1 + Real.log c) (Real.log (1 / ε)) ≤ 6 :=
        le_trans (min_le_left _ _) h_log_c
      linarith
  · -- 分支 2（`c ≥ 32`）：取 `m = min m_c m_ε` 的 Base-32 护城河树并拼接 `T` 个不相交平移副本！
    have hc32' : 32 ≤ c := le_of_not_gt hc32
    obtain ⟨mc, hmc_lo, hmc_hi⟩ := exists_pow_bracket 32 (by norm_num) c hc32'
    have h_inv2eps : (16 : ℝ) ≤ 1 / (2 * ε) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hε_hi])
    obtain ⟨me, hme_lo, hme_hi⟩ := exists_pow_bracket 16 (by norm_num) (1 / (2 * ε)) h_inv2eps
    let m := Nat.min mc me
    have hm_le_mc : m ≤ mc := Nat.min_le_left mc me
    have hm_le_me : m ≤ me := Nat.min_le_right mc me
    have h_fat_m : (32 : ℝ) ^ (m + 1) ≤ c := by
      calc (32 : ℝ) ^ (m + 1) ≤ (32 : ℝ) ^ (mc + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ c := hmc_lo
    let S0 : ℕ := (m + 2) * (4 ^ m)
    have hS0_pos : 0 < S0 := by dsimp [S0]; positivity
    have hS0_le : (S0 : ℝ) ≤ 1 / (2 * ε) := by
      have h1 : S0 ≤ 16 ^ (m + 1) := single_copy_size_le_pow16 m
      have h2 : (16 : ℝ) ^ (m + 1) ≤ (16 : ℝ) ^ (me + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (S0 : ℝ) ≤ ((16 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (16 : ℝ) ^ (m + 1) := by push_cast; rfl
        _ ≤ (16 : ℝ) ^ (me + 1) := h2
        _ ≤ 1 / (2 * ε) := hme_lo
    let r : ℕ := (m + 2) / 3 + 1
    have hr1 : 1 ≤ r := by dsimp [r]; omega
    have hr_3 : 3 * (r - 1) ≤ m + 2 := by dsimp [r]; omega
    have hr_lower : ((m + 2 : ℕ) : ℝ) / 3 ≤ (r : ℝ) := by
      have : m + 2 ≤ 3 * r := by dsimp [r]; omega
      have hcast : ((m + 2 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    let X : ℝ := (r : ℝ) / (ε * (S0 : ℝ))
    have hX_ge2 : 2 ≤ X := by
      dsimp [X]
      apply (le_div_iff₀ (by positivity)).mpr
      have h_es : ε * (S0 : ℝ) ≤ 1 / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * ε)).mp hS0_le
        linarith only [this]
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith only [h_es, hr_ge1]
    obtain ⟨T, hT1, hT_lo, hT_hi⟩ := exists_copy_count X hX_ge2
    -- 构造总椭圆族 F = image (shiftedNodeEllipse m) (range T ×ˢ univ)
    let idxSet : Finset (ℕ × DualNode m) := (Finset.range T) ×ˢ (univ : Finset (DualNode m))
    let emb (p : ℕ × DualNode m) : SemiAxisEllipse2 ℝ := shiftedNodeEllipse m p.1 p.2
    have h_emb_inj : Function.Injective emb := shiftedNodeEllipse_injective m
    have h_t_inj : ∀ t : ℕ, Function.Injective (shiftedNodeEllipse m t) :=
      fun t a b h => congrArg Prod.snd (@h_emb_inj (t, a) (t, b) h)
    let F : Finset (SemiAxisEllipse2 ℝ) := idxSet.image emb
    have h_dual_card : (univ : Finset (DualNode m)).card = S0 := by
      simp [DualNode, S0, Fintype.card_prod, Fintype.card_pi]
    have hF_card : F.card = T * S0 := by
      rw [card_image_of_injective _ h_emb_inj, card_product, card_range, h_dual_card]
    have h_eps_F_lt_r : ε * (F.card : ℝ) < (r : ℝ) := by
      rw [hF_card, Nat.cast_mul]
      have h1 := (lt_div_iff₀ (show 0 < ε * (S0 : ℝ) by positivity)).mp hT_hi
      linarith only [h1]
    refine ⟨F, ?_, ?_, ?_⟩
    · have h0_nd : DualNode m := (0, fun _ => 0)
      exact ⟨emb (0, h0_nd), mem_image.mpr ⟨(0, h0_nd), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩, rfl⟩⟩
    · intro E hE
      obtain ⟨p, _, rfl⟩ := mem_image.mp hE
      exact shiftedNodeEllipse_isFat m p.1 p.2 h_fat_m
    · intro N hN
      -- 对每个平移副本 t ∈ range T，证明 `S0 ≤ 2 * N_t.card`！
      let copySet (t : ℕ) : Finset (SemiAxisEllipse2 ℝ) :=
        (univ : Finset (DualNode m)).image (shiftedNodeEllipse m t)
      have h_copy_sub : ∀ t ∈ Finset.range T, copySet t ⊆ F := by
        intro t ht E hE
        obtain ⟨nd, hnd, rfl⟩ := mem_image.mp hE
        exact mem_image.mpr ⟨(t, nd), mem_product.mpr ⟨ht, hnd⟩, rfl⟩
      have h_copy_disj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint copySet := by
        intro t1 _ t2 _ hne
        change Disjoint (copySet t1) (copySet t2)
        rw [Finset.disjoint_left]
        intro E h1 h2
        obtain ⟨nd1, _, rfl⟩ := mem_image.mp h1
        obtain ⟨nd2, _, heq⟩ := mem_image.mp h2
        have := @h_emb_inj (t2, nd2) (t1, nd1) heq
        exact hne (congrArg Prod.fst this).symm
      have h_each_copy : ∀ t ∈ Finset.range T, S0 ≤ 2 * (N ∩ copySet t).card := by
        intro t ht
        -- 把 N ∩ copySet t 拉回 DualNode m 上的子集 S_t，令补集 I_t = univ \ S_t
        let S_t : Finset (DualNode m) := (univ : Finset (DualNode m)).filter
          (fun nd => shiftedNodeEllipse m t nd ∈ N)
        let I_t : Finset (DualNode m) := (univ : Finset (DualNode m)) \ S_t
        have h_St_card : S_t.card = (N ∩ copySet t).card := by
          have h_img : S_t.image (shiftedNodeEllipse m t) = N ∩ copySet t := by
            ext E
            simp only [S_t, copySet, mem_image, mem_filter, mem_univ, true_and, mem_inter]
            constructor
            · rintro ⟨nd, hEN, rfl⟩; exact ⟨hEN, nd, rfl⟩
            · rintro ⟨hEN, nd, rfl⟩; exact ⟨nd, hEN, rfl⟩
          rw [← h_img]
          exact (card_image_of_injective _ (h_t_inj t)).symm
        have h_part : S_t.card + I_t.card = S0 := by
          have hs := card_sdiff_add_card_eq_card (s := S_t) (t := (univ : Finset (DualNode m))) (subset_univ _)
          change I_t.card + S_t.card = (univ : Finset (DualNode m)).card at hs
          rw [h_dual_card] at hs; omega
        by_contra h_small
        have h_It_large : 3 * (r - 1) * (4 ^ m) < 2 * I_t.card := by
          have h_mul3 : 3 * (r - 1) * (4 ^ m) ≤ S0 := Nat.mul_le_mul_right (4 ^ m) hr_3
          omega
        obtain ⟨wx, wy, hH_card, hH_sub⟩ := pach_tardos_lemma_2_1 m r hr1 I_t h_It_large
        let pt := shiftedWitnessPt m t wx wy
        let H := (univ : Finset (DualNode m)).filter (fun nd => nodeCovers nd wx wy)
        -- 全集 F 中覆盖 pt 的椭圆集恰为 H.image (shiftedNodeEllipse m t)！
        have h_F_cov : F.filter (fun E => E.contains pt) = H.image (shiftedNodeEllipse m t) := by
          ext E
          simp only [F, idxSet, H, mem_filter, mem_image, mem_product, mem_range, mem_univ, and_true, true_and]
          constructor
          · rintro ⟨⟨⟨t', nd⟩, ht', rfl⟩, h_cont⟩
            obtain ⟨rfl, hcov⟩ := (shiftedNodeEllipse_contains_iff m t' t nd wx wy).mp h_cont
            exact ⟨nd, hcov, rfl⟩
          · rintro ⟨nd, hcov, rfl⟩
            refine ⟨⟨(t, nd), mem_range.mp ht, rfl⟩, ?_⟩
            exact (shiftedNodeEllipse_contains_iff m t t nd wx wy).mpr ⟨rfl, hcov⟩
        have h_F_cov_card : (F.filter (fun E => E.contains pt)).card = H.card := by
          rw [h_F_cov]
          exact card_image_of_injective _ (h_t_inj t)
        have h_pt_heavy : ε * (F.card : ℝ) < ((F.filter (fun E => E.contains pt)).card : ℝ) := by
          rw [h_F_cov_card]
          exact lt_of_lt_of_le h_eps_F_lt_r (by exact_mod_cast hH_card)
        obtain ⟨E_hit, hE_in_N, hE_cont⟩ := hN.2 pt h_pt_heavy
        have hE_in_cov : E_hit ∈ H.image (shiftedNodeEllipse m t) := by
          rw [← h_F_cov]; exact mem_filter.mpr ⟨hN.1 hE_in_N, hE_cont⟩
        obtain ⟨nd_hit, hnd_H, rfl⟩ := mem_image.mp hE_in_cov
        have hnd_It : nd_hit ∈ I_t := hH_sub hnd_H
        have hnd_not_St : nd_hit ∉ S_t := (mem_sdiff.mp hnd_It).2
        apply hnd_not_St
        exact mem_filter.mpr ⟨mem_univ _, hE_in_N⟩
      -- 汇总 T 个互不相交副本的下界：`T * S0 ≤ 2 * N.card`
      have h_N_inter_disj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun t => N ∩ copySet t) := by
        intro t1 ht1 t2 ht2 hne
        exact (h_copy_disj ht1 ht2 hne).mono inter_subset_right inter_subset_right
      have h_N_union_sub : (Finset.range T).biUnion (fun t => N ∩ copySet t) ⊆ N := by
        intro E hE
        obtain ⟨_, _, hEN⟩ := mem_biUnion.mp hE
        exact (mem_inter.mp hEN).1
      have h_2N_ge : T * S0 ≤ 2 * N.card := by
        calc T * S0 = ∑ _t ∈ Finset.range T, S0 := by simp
          _ ≤ ∑ t ∈ Finset.range T, 2 * (N ∩ copySet t).card := sum_le_sum h_each_copy
          _ = 2 * ∑ t ∈ Finset.range T, (N ∩ copySet t).card := by rw [← mul_sum]
          _ = 2 * ((Finset.range T).biUnion (fun t => N ∩ copySet t)).card := by
            rw [card_biUnion h_N_inter_disj]
          _ ≤ 2 * N.card := Nat.mul_le_mul_left 2 (card_le_card h_N_union_sub)
      -- 导出实数不等式：`ε * N.card ≥ (m + 2) / 12 ≥ (1 / 72) * min (1 + log c) (log (1 / ε))`！
      have h_eps_TS0 : (r : ℝ) / 2 ≤ ε * ((T * S0 : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul_of_nonneg_left hT_lo (show 0 ≤ ε * (S0 : ℝ) by positivity)
        dsimp [X] at h1
        have h_pos : (0 : ℝ) < ε * (S0 : ℝ) := by positivity
        have h_eq : ε * (S0 : ℝ) * ((r : ℝ) / (ε * (S0 : ℝ)) / 2) = (r : ℝ) / 2 := by
          field_simp [h_pos.ne']
        rw [h_eq] at h1
        linarith only [h1]
      have h_eps_N : ((m + 2 : ℕ) : ℝ) / 12 ≤ ε * (N.card : ℝ) := by
        have h2N_real : ((T * S0 : ℕ) : ℝ) ≤ 2 * (N.card : ℝ) := by exact_mod_cast h_2N_ge
        have h_mul := mul_le_mul_of_nonneg_left h2N_real hε_pos.le
        linarith only [hr_lower, h_eps_TS0, h_mul]
      -- 对数双分支上界：`min (1 + log c) (log (1 / ε)) ≤ 6 * (m + 2)`
      have h_log32 : Real.log 32 ≤ 5 := by
        have h32 : Real.log 32 = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [h32, hlog2]
      have h_log16 : Real.log 16 ≤ 4 := by
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [h16, hlog2]
      have h_c_branch : 1 + Real.log c ≤ 6 * ((mc + 2 : ℕ) : ℝ) := by
        have h1 : Real.log c ≤ Real.log ((32 : ℝ) ^ (mc + 2)) :=
          Real.log_le_log (by linarith only [hc32']) hmc_hi.le
        rw [Real.log_pow] at h1
        have h_ge2 : (2 : ℝ) ≤ ((mc + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ mc + 2 by omega)
        have h_m5 : ((mc + 2 : ℕ) : ℝ) * Real.log 32 ≤ ((mc + 2 : ℕ) : ℝ) * 5 :=
          mul_le_mul_of_nonneg_left h_log32 (by linarith only [h_ge2])
        linarith only [h1, h_ge2, h_m5]
      have h_e_branch : Real.log (1 / ε) ≤ 6 * ((me + 2 : ℕ) : ℝ) := by
        have h_split : (1 / ε : ℝ) = 2 * (1 / (2 * ε)) := by field_simp [hε_pos.ne']
        have h_log_split : Real.log (1 / ε) = Real.log 2 + Real.log (1 / (2 * ε)) := by
          rw [h_split, Real.log_mul (by norm_num) (by positivity)]
        have h1 : Real.log (1 / (2 * ε)) ≤ Real.log ((16 : ℝ) ^ (me + 2)) :=
          Real.log_le_log (by positivity) hme_hi.le
        rw [Real.log_pow] at h1
        have h_ge2 : (2 : ℝ) ≤ ((me + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ me + 2 by omega)
        have h_m4 : ((me + 2 : ℕ) : ℝ) * Real.log 16 ≤ ((me + 2 : ℕ) : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left h_log16 (by linarith only [h_ge2])
        linarith only [h_log_split, hlog2, h1, h_ge2, h_m4]
      have h_min_le : min (1 + Real.log c) (Real.log (1 / ε)) ≤ 6 * ((m + 2 : ℕ) : ℝ) := by
        by_cases h_le : mc ≤ me
        · have h_mc : m = mc := Nat.min_eq_left h_le
          rw [h_mc]
          exact le_trans (min_le_left _ _) h_c_branch
        · have h_me : m = me := Nat.min_eq_right (le_of_not_ge h_le)
          rw [h_me]
          exact le_trans (min_le_right _ _) h_e_branch
      linarith only [h_eps_N, h_min_le]

/-- **定理 32.1b（`c`-胖轴平行开椭圆对偶 ε-网双分支紧下界主定理——标准非严格阈值 `≥ ε|F|` 版）**：
    同一有限 `c`-胖开椭圆族 `F` 对标准非严格阈值对偶 ε-网 `DualNetAtLeast` 亦无条件给出 `(1/72) * min(1 + ln c, ln(1/ε))` 下界！ -/
theorem cfat_dual_net_lower_bound (c ε : ℝ) (hc : 1 ≤ c) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 32) :
    ∃ F : Finset (SemiAxisEllipse2 ℝ),
      F.Nonempty ∧
      (∀ E ∈ F, E.isFat c) ∧
      (∀ N : Finset (SemiAxisEllipse2 ℝ), DualNetAtLeast SemiAxisEllipse2.contains ε F N →
        (1 / 72 : ℝ) * min (1 + Real.log c) (Real.log (1 / ε)) ≤ ε * (N.card : ℝ)) := by
  obtain ⟨F, hne, hfat, hbound⟩ := cfat_dual_net_lower_bound_strict c ε hc hε_pos hε_hi
  exact ⟨F, hne, hfat, fun N hN => hbound N hN.toStrict⟩

end
end EpsNets3D
