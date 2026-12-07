module

public import EpsNets3D.FatEllipseWeakNet
public import EpsNetsAnalysis.GeometricNets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace EpsNets3D
noncomputable section
open Set
open scoped Classical

private theorem countPts_filter (E : SemiAxisEllipse2 ℝ) (ps : List (ℝ × ℝ)) :
    countPtsIn E ps = (ps.filter fun x => @decide _ (Classical.propDecidable (E.contains x))).length := by
  classical
  induction ps with
  | nil => rfl
  | cons a l ih => by_cases h : E.contains a <;> simp [countPtsIn, h, ih, Nat.add_comm]

/-- 在无重点表上，用有限集合过滤后的基数计算椭圆内的样本数。 -/
theorem countPtsIn_card_filter (E : SemiAxisEllipse2 ℝ) (ps : List (ℝ × ℝ)) (hd : ps.Nodup) :
    countPtsIn E ps = (ps.toFinset.filter E.contains).card := by
  rw [countPts_filter, ← List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
  congr 1
  ext z
  simp

/-- 两个不同样本点的坐标差有统一的正下界。 -/
private theorem sep_of_finite (s : Finset (ℝ × ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      δ ≤ max |a.1-b.1| |a.2-b.2| := by
  classical
  let v := (s ×ˢ s).image fun ab => max |ab.1.1-ab.2.1| |ab.1.2-ab.2.2|
  let w := insert 1 (v.filter (0 < ·))
  have hn : w.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  have hm := w.min'_mem hn
  refine ⟨w.min' hn, ?_, ?_⟩
  · simp only [w, Finset.mem_insert, Finset.mem_filter] at hm
    rcases hm with h|h
    · rw [h]; norm_num
    · exact h.2
  · intro a ha b hb hab
    have hp : 0 < max |a.1-b.1| |a.2-b.2| := by
      by_contra! h
      have h1 := (max_le_iff.mp h).1
      have h2 := (max_le_iff.mp h).2
      exact hab (Prod.ext (by simpa [sub_eq_zero] using h1) (by simpa [sub_eq_zero] using h2))
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩, hp⟩

private theorem real_heavy_radius (ps : List (ℝ × ℝ)) (hd : ps.Nodup) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : SemiAxisEllipse2 ℝ, 2 ≤ countPtsIn E ps → δ ≤ E.maxAxis := by
  classical
  obtain ⟨u, hu, hsep⟩ := sep_of_finite ps.toFinset
  refine ⟨u/2, by positivity, ?_⟩
  intro E hE
  rw [countPts_filter] at hE
  let l := ps.filter (fun x => decide (E.contains x))
  have hl : 2 ≤ l.length := hE
  have hnd : l.Nodup := List.Pairwise.filter _ hd
  obtain ⟨a,b,tail,ht⟩ : ∃ a b tail, l = a::b::tail := by
    cases ht0 : l with
    | nil => simp_all
    | cons a rest => cases ht1 : rest with
      | nil => simp_all
      | cons b t => exact ⟨_,_,_,rfl⟩
  have hab : a ≠ b := by rw [ht] at hnd; exact fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have mems (x) (hx : x ∈ l) : x ∈ ps ∧ E.contains x := by simpa [l] using List.mem_filter.mp hx
  have ma := mems a (by simp [ht])
  have mb := mems b (by simp [ht])
  have hs := hsep a (by simpa using ma.1) b (by simpa using mb.1) hab
  obtain ⟨ax,ay⟩ := E.coord_offset_lt_maxAxis a ma.2
  obtain ⟨bx,byy⟩ := E.coord_offset_lt_maxAxis b mb.2
  have hR := E.maxAxis_pos
  have bounds (x R : ℝ) (hR : 0 < R) (h : x*x < R*R) : -R < x ∧ x < R := by
    constructor
    · by_contra! hn; nlinarith [mul_nonneg (show 0 ≤ -x-R by linarith) (show 0 ≤ -x+R by linarith)]
    · by_contra! hn; nlinarith [mul_nonneg (show 0 ≤ x-R by linarith) (show 0 ≤ x+R by linarith)]
  have ba := bounds _ _ hR ax
  have bb := bounds _ _ hR bx
  have bc := bounds _ _ hR ay
  have bd := bounds _ _ hR byy
  have hm : max |a.1-b.1| |a.2-b.2| ≤ 2*E.maxAxis :=
    max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- 全体二胖开椭圆的实平面弱网；调用者不必提供下确界或近似最小元。 -/
theorem all_two_fat_real_weak_net (ps : List (ℝ × ℝ)) (hd : ps.Nodup) (r : Nat) (hr : 0 < r) :
    ∃ net : List (ℝ × ℝ), net.length ≤ 625*(ps.length/r) ∧
      ∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat → r ≤ countPtsIn E ps → ∃ q ∈ net, E.contains q := by
  classical
  by_cases hr1 : r = 1
  · subst r; refine ⟨ps, by simp; omega, ?_⟩
    intro E _ h
    rw [countPts_filter] at h
    by_contra! hn
    have emp : (ps.filter (fun q => decide (E.contains q))) = [] := List.filter_eq_nil_iff.mpr (by simpa using hn)
    rw [emp] at h; contradiction
  apply uncountable_2fat_weak_net_existsF r hr (fun E => E.isTwoFat) (fun _ h => h) _ ps.length ps hd (Nat.le_refl _)
  intro s hs hex
  let R : Set ℝ := {v | ∃ E : SemiAxisEllipse2 ℝ, (E.isTwoFat ∧ r ≤ countPtsIn E s) ∧ E.maxAxis = v}
  obtain ⟨E,hE⟩ := hex
  have hne : R.Nonempty := ⟨_, E, hE, rfl⟩
  obtain ⟨u,hu,huR⟩ := real_heavy_radius s hs
  have hl : u ∈ lowerBounds R := by
    rintro _ ⟨G,hG,rfl⟩; apply huR G; omega
  have hpos : 0 < sInf R := lt_of_lt_of_le hu (le_csInf hne hl)
  obtain ⟨v, hv, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf R < 2*sInf R by linarith)
  obtain ⟨A,hA,rfl⟩ := hv
  refine ⟨A,hA,?_⟩
  intro B hB
  have hle := csInf_le (show BddBelow R from ⟨u,hl⟩) (show B.maxAxis ∈ R from ⟨B,hB,rfl⟩)
  linarith
/-- 全体实平面轴平行胖椭圆共享一张弱网。桶数 M 只须满足 c² ≤ 2^M。 -/
theorem all_cfat_real_weak_net (ps : List (ℝ × ℝ)) (hd : ps.Nodup) (r : ℕ) (hr : 0 < r)
    (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (hM : 0 < M) (hcM : c*c ≤ pow2F M) :
    ∃ net : List (ℝ × ℝ), net.length ≤ 625*M*(ps.length/r) ∧
      ∀ E : SemiAxisEllipse2 ℝ, E.isFat c → r ≤ countPtsIn E ps → ∃ q ∈ net, E.contains q := by
  classical
  have hc0 : 0 < c := by linarith
  have buckets (k : ℕ) : ∃ net : List (ℝ × ℝ), net.length ≤ 625*k*(ps.length/r) ∧
      ∀ j < k, ∀ E : SemiAxisEllipse2 ℝ, (pow2F j / c)*E.b ≤ E.a →
        E.a ≤ (2*(pow2F j / c))*E.b → r ≤ countPtsIn E ps → ∃ q ∈ net, E.contains q := by
    induction k with
    | zero => exact ⟨[],by simp,by simp⟩
    | succ k ih =>
      obtain ⟨old, hlen, hold⟩ := ih
      let a : ℝ := pow2F k / c
      have ha : 0 < a := div_pos (pow2F_pos k) hc0
      let up (p : ℝ × ℝ) := (p.1, a*p.2)
      let down (p : ℝ × ℝ) := (p.1,p.2/a)
      have hinj : Function.Injective up := by
        rintro ⟨x,y⟩ ⟨u,v⟩ h
        simpa [up, ha.ne'] using h
      obtain ⟨net, hn, hit⟩ := all_two_fat_real_weak_net (ps.map up) (hd.map hinj) r hr
      refine ⟨old ++ net.map down, ?_, ?_⟩
      · simp only [List.length_append,List.length_map] at hn ⊢
        rw [Nat.mul_succ, Nat.add_mul]; omega
      · intro j hj E lo hi hh
        by_cases hjk : j < k
        · obtain ⟨t,ht,hE⟩ := hold j hjk E lo hi hh
          exact ⟨t,List.mem_append_left _ ht,hE⟩
        · have : j = k := by omega
          subst j
          obtain ⟨h2,_,hdown⟩ := scaleEllY_isTwoFat_and_iff a ha E lo hi
          have hr' := countPtsIn_scaleEllY a ha E ps lo hi
          obtain ⟨t,ht,hE⟩ := hit (scaleEllY a ha E) h2 (by rw [hr']; exact hh)
          exact ⟨down t,List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩),(hdown t).mp hE⟩
  obtain ⟨net, hn, hh⟩ := buckets M
  refine ⟨net, hn, ?_⟩
  intro E hf hcnt
  obtain ⟨j,hj,hlo,hhi⟩ := dyadic_buckets_cover_cfat c E.a E.b hc0 E.a_pos E.b_pos M hM hf.2 (by
    calc c*E.a ≤ c*(c*E.b) := mul_le_mul_of_nonneg_left hf.1 hc0.le
         _ = (c*c)*E.b := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcM E.b_pos.le)
  exact hh j hj E hlo hhi hcnt

/-! ### 2. 定理 32.1a 补强（一）：直接从点集出发的四点包围盒圆盘代理确定性弱网与多项式候选复杂度 -/

/-- 由四个样本点 `(u1, v1, u2, v2)` 直接生成显式轴平行包围盒开圆盘候选（零外部椭圆候选列表、零 `sInf`） -/
def bboxDiskOf4 (u1 v1 u2 v2 : ℝ × ℝ) : List (SemiAxisEllipse2 ℝ) :=
  let D := max |v1.1 - u1.1| |v2.2 - u2.2|
  if hD : 0 < D then
    [{ cx := (u1.1 + v1.1) / 2, cy := (u2.2 + v2.2) / 2, a := D, b := D, a_pos := hD, b_pos := hD }]
  else []

/-- 从点表 `s` 枚举全部 `O(|s|^4)` 个显式四点包围盒圆盘候选 -/
def candidateDisksFromPts (s : List (ℝ × ℝ)) : List (SemiAxisEllipse2 ℝ) :=
  s.flatMap fun u1 => s.flatMap fun v1 => s.flatMap fun u2 => s.flatMap fun v2 =>
    bboxDiskOf4 u1 v1 u2 v2

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (f a).length ≤ B := hB a (List.mem_cons_self ..)
    have hr : (rest.flatMap f).length ≤ rest.length * B :=
      ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    calc (f a).length + (rest.flatMap f).length
        ≤ B + rest.length * B := Nat.add_le_add ha hr
      _ = (rest.length + 1) * B := by ring

/-- 每轮候选圆盘列表长度严格不超过 `|s|^4` -/
theorem candidateDisksFromPts_length_le (s : List (ℝ × ℝ)) :
    (candidateDisksFromPts s).length ≤ s.length ^ 4 := by
  unfold candidateDisksFromPts
  have h1 : ∀ u1 v1 u2 : ℝ × ℝ,
      (s.flatMap fun v2 => bboxDiskOf4 u1 v1 u2 v2).length ≤ s.length * 1 := by
    intro u1 v1 u2
    apply flatMap_length_le_mul
    intro v2 _
    unfold bboxDiskOf4; dsimp only
    split_ifs <;> simp
  have h2 : ∀ u1 v1 : ℝ × ℝ,
      (s.flatMap fun u2 => s.flatMap fun v2 => bboxDiskOf4 u1 v1 u2 v2).length ≤
      s.length * (s.length * 1) := by
    intro u1 v1; apply flatMap_length_le_mul; intro u2 _; exact h1 u1 v1 u2
  have h3 : ∀ u1 : ℝ × ℝ,
      (s.flatMap fun v1 => s.flatMap fun u2 => s.flatMap fun v2 => bboxDiskOf4 u1 v1 u2 v2).length ≤
      s.length * (s.length * (s.length * 1)) := by
    intro u1; apply flatMap_length_le_mul; intro v1 _; exact h2 u1 v1
  have h4 := flatMap_length_le_mul s
    (fun u1 => s.flatMap fun v1 => s.flatMap fun u2 => s.flatMap fun v2 => bboxDiskOf4 u1 v1 u2 v2)
    (s.length * (s.length * (s.length * 1))) (fun u1 _ => h3 u1)
  calc (s.flatMap _).length ≤ s.length * (s.length * (s.length * (s.length * 1))) := h4
    _ = s.length ^ 4 := by ring

private def minXPt (p0 : ℝ × ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => p0
  | p :: ps => let m := minXPt p ps; if p0.1 ≤ m.1 then p0 else m

private def maxXPt (p0 : ℝ × ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => p0
  | p :: ps => let m := maxXPt p ps; if m.1 ≤ p0.1 then p0 else m

private def minYPt (p0 : ℝ × ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => p0
  | p :: ps => let m := minYPt p ps; if p0.2 ≤ m.2 then p0 else m

private def maxYPt (p0 : ℝ × ℝ) : List (ℝ × ℝ) → ℝ × ℝ
  | [] => p0
  | p :: ps => let m := maxYPt p ps; if m.2 ≤ p0.2 then p0 else m

private theorem minXPt_spec (p0 : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    minXPt p0 ps ∈ p0 :: ps ∧ ∀ q ∈ p0 :: ps, (minXPt p0 ps).1 ≤ q.1 := by
  induction ps generalizing p0 with
  | nil => simp [minXPt]
  | cons p1 rest ih =>
    obtain ⟨hm_in, hm_le⟩ := ih p1
    dsimp only [minXPt]
    split_ifs with h
    · refine ⟨List.mem_cons_self .., fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · exact le_rfl
      · exact h.trans (hm_le q h_in)
    · refine ⟨List.mem_cons_of_mem p0 hm_in, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · linarith
      · exact hm_le q h_in

private theorem maxXPt_spec (p0 : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    maxXPt p0 ps ∈ p0 :: ps ∧ ∀ q ∈ p0 :: ps, q.1 ≤ (maxXPt p0 ps).1 := by
  induction ps generalizing p0 with
  | nil => simp [maxXPt]
  | cons p1 rest ih =>
    obtain ⟨hm_in, hm_ge⟩ := ih p1
    dsimp only [maxXPt]
    split_ifs with h
    · refine ⟨List.mem_cons_self .., fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · exact le_rfl
      · exact (hm_ge q h_in).trans h
    · refine ⟨List.mem_cons_of_mem p0 hm_in, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · linarith
      · exact hm_ge q h_in

private theorem minYPt_spec (p0 : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    minYPt p0 ps ∈ p0 :: ps ∧ ∀ q ∈ p0 :: ps, (minYPt p0 ps).2 ≤ q.2 := by
  induction ps generalizing p0 with
  | nil => simp [minYPt]
  | cons p1 rest ih =>
    obtain ⟨hm_in, hm_le⟩ := ih p1
    dsimp only [minYPt]
    split_ifs with h
    · refine ⟨List.mem_cons_self .., fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · exact le_rfl
      · exact h.trans (hm_le q h_in)
    · refine ⟨List.mem_cons_of_mem p0 hm_in, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · linarith
      · exact hm_le q h_in

private theorem maxYPt_spec (p0 : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    maxYPt p0 ps ∈ p0 :: ps ∧ ∀ q ∈ p0 :: ps, q.2 ≤ (maxYPt p0 ps).2 := by
  induction ps generalizing p0 with
  | nil => simp [maxYPt]
  | cons p1 rest ih =>
    obtain ⟨hm_in, hm_ge⟩ := ih p1
    dsimp only [maxYPt]
    split_ifs with h
    · refine ⟨List.mem_cons_self .., fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · exact le_rfl
      · exact (hm_ge q h_in).trans h
    · refine ⟨List.mem_cons_of_mem p0 hm_in, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h_in
      · linarith
      · exact hm_ge q h_in

private theorem countPtsIn_mono {A B : SemiAxisEllipse2 ℝ} (xs : List (ℝ × ℝ))
    (h : ∀ w ∈ xs, A.contains w → B.contains w) :
    countPtsIn A xs ≤ countPtsIn B xs := by
  induction xs with
  | nil => simp [countPtsIn]
  | cons x rest ih =>
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem x hw))
    simp only [countPtsIn]
    by_cases hAx : A.contains x
    · have hBx : B.contains x := h x (List.mem_cons_self ..) hAx
      simp [hAx, hBx]; omega
    · by_cases hBx : B.contains x <;> simp [hAx, hBx] <;> omega

/-- 目标椭圆内有两个样本，其无穷范数距离至少为给定半径。 -/
def HasSampleSpan (ps : List (ℝ × ℝ)) (E : SemiAxisEllipse2 ℝ) (R : ℝ) : Prop :=
  ∃ a ∈ ps, ∃ b ∈ ps, E.contains a ∧ E.contains b ∧ R ≤ max |b.1-a.1| |b.2-a.2|

private theorem proxy_with_span (s : List (ℝ × ℝ)) (hd : s.Nodup)
    (r : ℕ) (hr2 : 2 ≤ r) (E : SemiAxisEllipse2 ℝ) (hE : r ≤ countPtsIn E s) :
    ∃ C ∈ candidateDisksFromPts s,
      C.a = C.b ∧ r ≤ countPtsIn C s ∧ C.maxAxis ≤ 2 * E.maxAxis ∧ HasSampleSpan s E C.maxAxis := by
  classical
  have h_filt_len : r ≤ (s.filter (fun x => decide (E.contains x))).length := by
    rwa [← countPts_filter]
  let l := s.filter (fun x => decide (E.contains x))
  have hl2 : 2 ≤ l.length := le_trans hr2 h_filt_len
  have hnd : l.Nodup := List.Pairwise.filter _ hd
  obtain ⟨a, b, tail, hlt⟩ : ∃ a b tail, l = a :: b :: tail := by
    cases h0 : l with
    | nil => simp [h0] at hl2
    | cons a rest =>
      cases h1 : rest with
      | nil => simp [h0, h1] at hl2
      | cons b t => exact ⟨a, b, t, rfl⟩
  have hab : a ≠ b := by
    rw [hlt] at hnd
    exact fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
  let u1 := minXPt a (b :: tail)
  let v1 := maxXPt a (b :: tail)
  let u2 := minYPt a (b :: tail)
  let v2 := maxYPt a (b :: tail)
  obtain ⟨hu1_in, hu1_le⟩ := minXPt_spec a (b :: tail)
  obtain ⟨hv1_in, hv1_ge⟩ := maxXPt_spec a (b :: tail)
  obtain ⟨hu2_in, hu2_le⟩ := minYPt_spec a (b :: tail)
  obtain ⟨hv2_in, hv2_ge⟩ := maxYPt_spec a (b :: tail)
  have mem_l (w : ℝ × ℝ) (hw : w ∈ a :: b :: tail) : w ∈ s ∧ E.contains w := by
    rw [← hlt] at hw
    simpa [l] using List.mem_filter.mp hw
  let D := max |v1.1 - u1.1| |v2.2 - u2.2|
  have hD_pos : 0 < D := by
    have ha_in : a ∈ a :: b :: tail := List.mem_cons_self ..
    have hb_in : b ∈ a :: b :: tail := List.mem_cons_of_mem a (List.mem_cons_self ..)
    have hax1 := hu1_le a ha_in; have hax2 := hv1_ge a ha_in
    have hbx1 := hu1_le b hb_in; have hbx2 := hv1_ge b hb_in
    have hay1 := hu2_le a ha_in; have hay2 := hv2_ge a ha_in
    have hby1 := hu2_le b hb_in; have hby2 := hv2_ge b hb_in
    by_cases hx : a.1 = b.1
    · have hy : a.2 ≠ b.2 := fun h => hab (Prod.ext hx h)
      have hpos_y : 0 < |v2.2 - u2.2| := by
        rcases lt_or_gt_of_ne hy with hlt_y | hgt_y
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact lt_of_lt_of_le hpos_y (le_max_right _ _)
    · have hpos_x : 0 < |v1.1 - u1.1| := by
        rcases lt_or_gt_of_ne hx with hlt_x | hgt_x
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact lt_of_lt_of_le hpos_x (le_max_left _ _)
  let C : SemiAxisEllipse2 ℝ :=
    { cx := (u1.1 + v1.1) / 2, cy := (u2.2 + v2.2) / 2, a := D, b := D, a_pos := hD_pos, b_pos := hD_pos }
  have hC_bbox : C ∈ bboxDiskOf4 u1 v1 u2 v2 := by
    unfold bboxDiskOf4
    dsimp only
    change C ∈ (if hD : 0 < D then
      [{ cx := (u1.1 + v1.1) / 2, cy := (u2.2 + v2.2) / 2, a := D, b := D, a_pos := hD, b_pos := hD }] else [])
    simp only [hD_pos, ↓reduceDIte]
    exact List.mem_singleton.mpr rfl
  have hC_cand : C ∈ candidateDisksFromPts s := by
    unfold candidateDisksFromPts
    exact List.mem_flatMap.mpr ⟨u1, (mem_l u1 hu1_in).1,
      List.mem_flatMap.mpr ⟨v1, (mem_l v1 hv1_in).1,
      List.mem_flatMap.mpr ⟨u2, (mem_l u2 hu2_in).1,
      List.mem_flatMap.mpr ⟨v2, (mem_l v2 hv2_in).1, hC_bbox⟩⟩⟩⟩
  have hC_max : C.maxAxis = D := by
    unfold SemiAxisEllipse2.maxAxis max2F; dsimp [C]; split_ifs <;> rfl
  -- 证明 E ∩ s ⊆ C
  have h_sub_C : ∀ w ∈ s, E.contains w → C.contains w := by
    intro w hws hEw
    have hw_l : w ∈ a :: b :: tail := by
      rw [← hlt]; exact List.mem_filter.mpr ⟨hws, decide_eq_true hEw⟩
    have hwx1 := hu1_le w hw_l; have hwx2 := hv1_ge w hw_l
    have hwy1 := hu2_le w hw_l; have hwy2 := hv2_ge w hw_l
    have hDx : v1.1 - u1.1 ≤ D := le_trans (le_abs_self _) (le_max_left _ _)
    have hDy : v2.2 - u2.2 ≤ D := le_trans (le_abs_self _) (le_max_right _ _)
    have h_abs_x : |w.1 - (u1.1 + v1.1) / 2| ≤ D / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs_y : |w.2 - (u2.2 + v2.2) / 2| ≤ D / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h_div_x : |(w.1 - (u1.1 + v1.1) / 2) / D| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hD_pos]
      exact (div_le_iff₀ hD_pos).mpr (by linarith)
    have h_div_y : |(w.2 - (u2.2 + v2.2) / 2) / D| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hD_pos]
      exact (div_le_iff₀ hD_pos).mpr (by linarith)
    have h_sq_x : ((w.1 - (u1.1 + v1.1) / 2) / D) * ((w.1 - (u1.1 + v1.1) / 2) / D) ≤ 1 / 4 := by
      have hm := mul_le_mul h_div_x h_div_x (abs_nonneg _) (by norm_num)
      rw [abs_mul_abs_self] at hm; linarith
    have h_sq_y : ((w.2 - (u2.2 + v2.2) / 2) / D) * ((w.2 - (u2.2 + v2.2) / 2) / D) ≤ 1 / 4 := by
      have hm := mul_le_mul h_div_y h_div_y (abs_nonneg _) (by norm_num)
      rw [abs_mul_abs_self] at hm; linarith
    unfold SemiAxisEllipse2.contains; dsimp only [C]
    linarith
  -- 证明 D ≤ 2 * E.maxAxis
  have hD_le_2R : D ≤ 2 * E.maxAxis := by
    have hR := E.maxAxis_pos
    have sq_bound (x R : ℝ) (hRp : 0 < R) (h : x * x < R * R) : -R < x ∧ x < R := by
      constructor
      · by_contra hn; nlinarith [mul_nonneg (show 0 ≤ -x - R by linarith) (show 0 ≤ -x + R by linarith)]
      · by_contra hn; nlinarith [mul_nonneg (show 0 ≤ x - R by linarith) (show 0 ≤ x + R by linarith)]
    have b_u1 := sq_bound _ _ hR (E.coord_offset_lt_maxAxis u1 (mem_l u1 hu1_in).2).1
    have b_v1 := sq_bound _ _ hR (E.coord_offset_lt_maxAxis v1 (mem_l v1 hv1_in).2).1
    have b_u2 := sq_bound _ _ hR (E.coord_offset_lt_maxAxis u2 (mem_l u2 hu2_in).2).2
    have b_v2 := sq_bound _ _ hR (E.coord_offset_lt_maxAxis v2 (mem_l v2 hv2_in).2).2
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine ⟨C,hC_cand,rfl,le_trans hE (countPtsIn_mono s h_sub_C),hC_max ▸ hD_le_2R,?_⟩
  rw [hC_max]
  by_cases hxy : |v2.2-u2.2| ≤ |v1.1-u1.1|
  · exact ⟨u1,(mem_l _ hu1_in).1,v1,(mem_l _ hv1_in).1,(mem_l _ hu1_in).2,
      (mem_l _ hv1_in).2,by simp [D,max_eq_left hxy]⟩
  · exact ⟨u2,(mem_l _ hu2_in).1,v2,(mem_l _ hv2_in).1,(mem_l _ hu2_in).2,
      (mem_l _ hv2_in).2,by simp [D,max_eq_right (le_of_not_ge hxy)]⟩

/-- **四点包围盒圆盘代理逼近引理**：
    对无重点表 `s`、`r ≥ 2` 及**任意**连续开椭圆 `E`（满足 `r ≤ countPtsIn E s`），
    `candidateDisksFromPts s` 中必存在一颗显式开圆盘 `C`，包含 `E ∩ s` 的全部样本点（故 `r ≤ countPtsIn C s`），
    且半径满足二近似界 `C.maxAxis ≤ 2 * E.maxAxis`！ -/
theorem exists_proxy_disk_of_heavy (s : List (ℝ × ℝ)) (hd : s.Nodup)
    (r : ℕ) (hr2 : 2 ≤ r) (E : SemiAxisEllipse2 ℝ) (hE : r ≤ countPtsIn E s) :
    ∃ C ∈ candidateDisksFromPts s,
      C.a = C.b ∧ r ≤ countPtsIn C s ∧ C.maxAxis ≤ 2 * E.maxAxis := by
  obtain ⟨C,h1,h2,h3,h4,_⟩ := proxy_with_span s hd r hr2 E hE
  exact ⟨C,h1,h2,h3,h4⟩

/-- 直接从点表运行的 `2`-胖椭圆弱网贪心剥离循环，同时统计实际评估的候选圆盘总数 -/
def directTwoFatLoop : ℕ → List (ℝ × ℝ) → ℕ → List (ℝ × ℝ) × ℕ
  | 0, _, _ => ([], 0)
  | fuel + 1, remPts, r =>
    if remPts.length < r then
      ([], 0)
    else
      let cands := candidateDisksFromPts remPts
      let active := cands.filter (fun C => decide (r ≤ countPtsIn C remPts))
      match active with
      | [] => ([], cands.length)
      | C0 :: rest =>
        let Cs := pickMinMaxAxis C0 rest
        let remPts' := remPts.filter (fun p => !decide (Cs.contains p))
        let tail := directTwoFatLoop fuel remPts' r
        (microGrid625 Cs ++ tail.1, cands.length + tail.2)

/-- 单点集直接构造 `2`-胖弱网主函数（含 `r = 1` 退化分支与评估统计） -/
def directTwoFatWeakNetWithStats (ps : List (ℝ × ℝ)) (r : ℕ) : List (ℝ × ℝ) × ℕ :=
  if r ≤ 1 then (ps, 0) else directTwoFatLoop ps.length ps r

private theorem directTwoFatLoop_sound (r B_len : ℕ) (hr2 : 2 ≤ r) :
    ∀ (fuel : ℕ) (remPts : List (ℝ × ℝ)),
      remPts.Nodup → remPts.length ≤ fuel → remPts.length ≤ B_len →
      let res := directTwoFatLoop fuel remPts r
      res.1.length ≤ 625 * (remPts.length / r) ∧
      res.2 ≤ (remPts.length / r + 1) * (B_len ^ 4) ∧
      (∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat → r ≤ countPtsIn E remPts → ∃ q ∈ res.1, E.contains q) := by
  have hr_pos : 0 < r := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro remPts _ h_fuel _
    cases remPts with
    | nil =>
      simp only [directTwoFatLoop, List.length_nil, Nat.zero_div, Nat.mul_zero, zero_add, one_mul, le_refl,
        Nat.zero_le, true_and]
      intro E _ hcnt; simp [countPtsIn] at hcnt; omega
    | cons _ _ => simp at h_fuel
  | succ fuel' ih =>
    intro remPts h_nd h_fuel h_B
    dsimp only [directTwoFatLoop]
    split_ifs with h_lt_r
    · refine ⟨by simp, by simp, ?_⟩
      intro E _ hcnt
      have h_le : countPtsIn E remPts ≤ remPts.length := by
        rw [countPts_filter]; exact List.length_filter_le _ _
      omega
    · let cands := candidateDisksFromPts remPts
      have h_cands_B : cands.length ≤ B_len ^ 4 :=
        le_trans (candidateDisksFromPts_length_le remPts) (Nat.pow_le_pow_left h_B 4)
      cases h_act : cands.filter (fun C => decide (r ≤ countPtsIn C remPts)) with
      | nil =>
        dsimp only
        refine ⟨by simp, ?_, ?_⟩
        · calc cands.length ≤ 1 * (B_len ^ 4) := by simpa using h_cands_B
            _ ≤ (remPts.length / r + 1) * (B_len ^ 4) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        · intro E _ hE_cnt
          obtain ⟨C, hC_in, _, hC_cnt, _⟩ := exists_proxy_disk_of_heavy remPts h_nd r hr2 E hE_cnt
          have h_mem : C ∈ cands.filter (fun C => decide (r ≤ countPtsIn C remPts)) :=
            List.mem_filter.mpr ⟨hC_in, decide_eq_true hC_cnt⟩
          rw [h_act] at h_mem; nomatch h_mem
      | cons C0 rest =>
        dsimp only
        let Cs := pickMinMaxAxis C0 rest
        obtain ⟨hCs_mem, hCs_min⟩ := pickMinMaxAxis_spec C0 rest
        have hCs_act : Cs ∈ cands.filter (fun C => decide (r ≤ countPtsIn C remPts)) := by
          rw [h_act]; exact hCs_mem
        have hCs_heavy : r ≤ countPtsIn Cs remPts := of_decide_eq_true (List.mem_filter.mp hCs_act).2
        let remPts' := remPts.filter (fun p => !decide (Cs.contains p))
        obtain ⟨h_drop, h_pres⟩ := filter_out_ellipse_counts Cs remPts
        have h_rem_le : remPts'.length + r ≤ remPts.length := by dsimp [remPts']; omega
        have h_div_step : remPts'.length / r + 1 ≤ remPts.length / r := by
          have h1 : (remPts'.length + r) / r = remPts'.length / r + 1 := Nat.add_div_right remPts'.length hr_pos
          have h2 : (remPts'.length + r) / r ≤ remPts.length / r := Nat.div_le_div_right h_rem_le
          omega
        obtain ⟨ih_len, ih_eval, ih_hit⟩ :=
          ih remPts' (List.Pairwise.filter _ h_nd) (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [List.length_append, microGrid625_length]
          have : 625 + 625 * (remPts'.length / r) = 625 * (remPts'.length / r + 1) := by ring
          nlinarith only [ih_len, h_div_step]
        · have h_ev1 : (remPts'.length / r + 1) * (B_len ^ 4) ≤ (remPts.length / r) * (B_len ^ 4) :=
            Nat.mul_le_mul_right _ h_div_step
          calc cands.length + (directTwoFatLoop fuel' remPts' r).2
              ≤ B_len ^ 4 + (remPts.length / r) * (B_len ^ 4) := Nat.add_le_add h_cands_B (le_trans ih_eval h_ev1)
            _ = (remPts.length / r + 1) * (B_len ^ 4) := by ring
        · intro E hE2 hE_cnt
          by_cases h_now : ∃ q ∈ microGrid625 Cs, E.contains q
          · obtain ⟨q, hq, hEq⟩ := h_now
            exact ⟨q, List.mem_append_left _ hq, hEq⟩
          · have h_miss : ∀ q ∈ microGrid625 Cs, ¬ E.contains q := fun q hq hEq => h_now ⟨q, hq, hEq⟩
            obtain ⟨CE, hCE_in, _, hCE_cnt, hCE_2E⟩ := exists_proxy_disk_of_heavy remPts h_nd r hr2 E hE_cnt
            have hCE_cons : CE ∈ C0 :: rest := by
              rw [← h_act]; exact List.mem_filter.mpr ⟨hCE_in, decide_eq_true hCE_cnt⟩
            have hCs_2E : Cs.maxAxis ≤ 2 * E.maxAxis := le_trans (hCs_min CE hCE_cons) hCE_2E
            have h_same := h_pres E hE2 hCs_2E h_miss
            have hE_cnt' : r ≤ countPtsIn E remPts' := by
              dsimp only [remPts']; rw [h_same]; exact hE_cnt
            obtain ⟨q, hq_t, hEq⟩ := ih_hit E hE2 hE_cnt'
            exact ⟨q, List.mem_append_right _ hq_t, hEq⟩

/-- 跨 `M` 个二进桶直接从点集构造 `c`-胖弱网并累计评估的候选圆盘总数（零外部椭圆列表、零 `sInf`） -/
def directCfatWeakNetAux (c : ℝ) (ps : List (ℝ × ℝ)) (r : ℕ) : ℕ → List (ℝ × ℝ) × ℕ
  | 0 => ([], 0)
  | m + 1 =>
    let prev := directCfatWeakNetAux c ps r m
    let a : ℝ := pow2F m / c
    let cur := directTwoFatWeakNetWithStats (ps.map (fun p => (p.1, a * p.2))) r
    (prev.1 ++ cur.1.map (fun q => (q.1, q.2 / a)), prev.2 + cur.2)

/-- **定理 32.1a（全连续 `c`-胖开椭圆族的直接点集多项式候选构造弱网定理）**：
    输入仅含互异实点表 `ps`（长度 `n`）、阈值 `r ≥ 1`、胖度 `c ≥ 1` 与满足 `c² ≤ 2^M` 的二进桶数 `M ≥ 1`
    （无需提供任何候选椭圆列表，也不使用非构造下确界 `sInf`），显式函数 `directCfatWeakNetAux c ps r M` 输出 `(net, evalCount)`：
    1. **线性-对数弱网规模**：`net.length ≤ 625 * M * (ps.length / r)`；
    2. **显式多项式候选圆盘评估界**：`evalCount ≤ M * (ps.length / r + 1) * (ps.length ^ 4)`；
    3. **全连续穿透性**：平面上**全体不可数个**满足 `E.isFat c` 且含至少 `r` 个样本点的连续开椭圆均被 `net` 严格命中！ -/
theorem direct_cfat_weak_net_poly_candidates (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (r : ℕ) (hr : 0 < r) (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (hM : 0 < M) (hcM : c * c ≤ pow2F M) :
    let res := directCfatWeakNetAux c ps r M
    res.1.length ≤ 625 * M * (ps.length / r) ∧
    res.2 ≤ M * (ps.length / r + 1) * (ps.length ^ 4) ∧
    (∀ E : SemiAxisEllipse2 ℝ, E.isFat c → r ≤ countPtsIn E ps → ∃ q ∈ res.1, E.contains q) := by
  classical
  have hc0 : 0 < c := by linarith
  have single_sound (a : ℝ) (ha : 0 < a) :
      let up (p : ℝ × ℝ) := (p.1, a * p.2)
      let cur := directTwoFatWeakNetWithStats (ps.map up) r
      cur.1.length ≤ 625 * (ps.length / r) ∧
      cur.2 ≤ (ps.length / r + 1) * (ps.length ^ 4) ∧
      (∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat → r ≤ countPtsIn E (ps.map up) → ∃ q ∈ cur.1, E.contains q) := by
    intro up cur
    have hinj : Function.Injective up := by
      rintro ⟨x, y⟩ ⟨u, v⟩ h; simpa [up, ha.ne'] using h
    have hnd_up : (ps.map up).Nodup := hd.map hinj
    by_cases hr1 : r ≤ 1
    · have hr_eq1 : r = 1 := by omega
      have hcur : cur = (ps.map up, 0) := by
        dsimp only [cur, directTwoFatWeakNetWithStats]
        simp only [hr1, ↓reduceIte]
      rw [hcur]
      dsimp only
      rw [List.length_map, hr_eq1, Nat.div_one]
      refine ⟨by omega, Nat.zero_le _, ?_⟩
      intro E _ hcnt
      rw [countPts_filter] at hcnt
      by_contra! hn
      have emp : ((ps.map up).filter (fun q => decide (E.contains q))) = [] :=
        List.filter_eq_nil_iff.mpr (by simpa using hn)
      rw [emp] at hcnt; simp at hcnt
    · have hr2 : 2 ≤ r := by omega
      have hcur : cur = directTwoFatLoop (ps.map up).length (ps.map up) r := by
        dsimp only [cur, directTwoFatWeakNetWithStats]
        simp only [hr1, ↓reduceIte]
      rw [hcur]
      simpa [List.length_map] using
        directTwoFatLoop_sound r (ps.map up).length hr2 (ps.map up).length (ps.map up) hnd_up (le_refl _) (le_refl _)
  have ind_buckets (k : ℕ) :
      let res := directCfatWeakNetAux c ps r k
      res.1.length ≤ 625 * k * (ps.length / r) ∧
      res.2 ≤ k * (ps.length / r + 1) * (ps.length ^ 4) ∧
      (∀ j < k, ∀ E : SemiAxisEllipse2 ℝ, (pow2F j / c) * E.b ≤ E.a →
        E.a ≤ (2 * (pow2F j / c)) * E.b → r ≤ countPtsIn E ps → ∃ q ∈ res.1, E.contains q) := by
    induction k with
    | zero => simp [directCfatWeakNetAux]
    | succ k ih =>
      obtain ⟨ih_len, ih_ev, ih_hit⟩ := ih
      let a : ℝ := pow2F k / c
      have ha : 0 < a := div_pos (pow2F_pos k) hc0
      obtain ⟨c_len, c_ev, c_hit⟩ := single_sound a ha
      simp only [directCfatWeakNetAux, List.length_append, List.length_map]
      refine ⟨?_, ?_, ?_⟩
      · calc (directCfatWeakNetAux c ps r k).1.length +
             (directTwoFatWeakNetWithStats (ps.map fun p => (p.1, a * p.2)) r).1.length
            ≤ 625 * k * (ps.length / r) + 625 * (ps.length / r) := Nat.add_le_add ih_len c_len
          _ = 625 * (k + 1) * (ps.length / r) := by ring
      · calc (directCfatWeakNetAux c ps r k).2 +
             (directTwoFatWeakNetWithStats (ps.map fun p => (p.1, a * p.2)) r).2
            ≤ k * (ps.length / r + 1) * (ps.length ^ 4) + (ps.length / r + 1) * (ps.length ^ 4) :=
              Nat.add_le_add ih_ev c_ev
          _ = (k + 1) * (ps.length / r + 1) * (ps.length ^ 4) := by ring
      · intro j hj E hlo hhi hcnt
        by_cases hjk : j < k
        · obtain ⟨q, hq, hEq⟩ := ih_hit j hjk E hlo hhi hcnt
          exact ⟨q, List.mem_append_left _ hq, hEq⟩
        · have hjeq : j = k := by omega
          subst hjeq
          obtain ⟨h2, _, hdown⟩ := scaleEllY_isTwoFat_and_iff a ha E hlo hhi
          have hr' := countPtsIn_scaleEllY a ha E ps hlo hhi
          obtain ⟨t, ht, hEt⟩ := c_hit (scaleEllY a ha E) h2 (by rw [hr']; exact hcnt)
          exact ⟨(t.1, t.2 / a), List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), (hdown t).mp hEt⟩
  obtain ⟨h_len, h_ev, h_hit⟩ := ind_buckets M
  refine ⟨h_len, h_ev, fun E hf hcnt => ?_⟩
  obtain ⟨j, hj, hlo, hhi⟩ := dyadic_buckets_cover_cfat c E.a E.b hc0 E.a_pos E.b_pos M hM hf.2 (by
    calc c * E.a ≤ c * (c * E.b) := mul_le_mul_of_nonneg_left hf.1 hc0.le
      _ = (c * c) * E.b := by ring
      _ ≤ pow2F M * E.b := mul_le_mul_of_nonneg_right hcM E.b_pos.le)
  exact h_hit j hj E hlo hhi hcnt

/-! ### 3. 定理 32.1a 补强（二）：微格整胞内含定理与 `(δ, κ)`-准均匀局部核心吸附强 ε-网推论 -/

/-- 一维 `25` 格点整胞夹断引理：必存在格点 `g = (k / 8) * Rs`（`-12 ≤ k ≤ 12`），使得对半宽 `Rs / 16` 邻域内
    **一切** `g'`（`|g' - g| ≤ Rs / 16`），均有 `(g' - Δ)² ≤ Rs² / 64` 或 `(g' - Δ)² + (49 / 256) * Rs² < (u - Δ)²`！ -/
private theorem one_dim_grid25_cell_dichotomy (Rs u delta : ℝ) (hRs : 0 < Rs) (hu_sq : u * u < Rs * Rs) :
    ∃ k : Int, -12 ≤ k ∧ k ≤ 12 ∧
      ∀ g' : ℝ, |g' - ((zCast k : ℝ) / 8) * Rs| ≤ Rs / 16 →
        ((g' - delta) * (g' - delta) ≤ (Rs * Rs) / 64) ∨
        ((g' - delta) * (g' - delta) + (49 / 256 : ℝ) * (Rs * Rs) < (u - delta) * (u - delta)) := by
  have hu_lt : u < Rs := by
    by_contra hge; nlinarith [mul_nonneg (show 0 ≤ u - Rs by linarith) (show 0 ≤ u + Rs by linarith)]
  have hu_gt : -Rs < u := by
    by_contra hle; nlinarith [mul_nonneg (show 0 ≤ -u - Rs by linarith) (show 0 ≤ -u + Rs by linarith)]
  let z := (8 * delta) / Rs
  by_cases h_hi : (12 : ℝ) < z
  · -- Far 正侧：取 k = 12（g = (3/2) * Rs），此时 delta > (3/2) * Rs
    refine ⟨12, by omega, by omega, ?_⟩
    have hc12 : (zCast 12 : ℝ) = 12 := by unfold zCast; norm_num
    rw [hc12]
    have h_d_gt : (12 / 8 : ℝ) * Rs < delta := by
      have hm := (lt_div_iff₀ hRs).mp h_hi
      linarith
    intro g' hg'
    obtain ⟨hg'_lo, hg'_hi⟩ := abs_le.mp hg'
    by_cases h_over : delta ≤ g'
    · left
      have h1 : 0 ≤ g' - delta := by linarith
      have h2 : g' - delta ≤ Rs / 16 := by linarith
      nlinarith
    · right
      let d1 := delta - g'
      let d2 := Rs - u
      let gap := g' - Rs
      have hd1 : 0 < d1 := by dsimp [d1]; linarith
      have hd2 : 0 < d2 := by dsimp [d2]; linarith
      have hgap : (7 / 16 : ℝ) * Rs ≤ gap := by dsimp [gap]; linarith
      have h_id : (u - delta) * (u - delta) - (g' - delta) * (g' - delta) =
          (d2 + gap) * (d2 + gap + 2 * d1) := by
        dsimp [d1, d2, gap]; ring
      nlinarith
  · by_cases h_lo : z < (-12 : ℝ)
    · -- Far 负侧：取 k = -12（g = -(3/2) * Rs），此时 delta < -(3/2) * Rs
      refine ⟨-12, by omega, by omega, ?_⟩
      have hcm12 : (zCast (-12) : ℝ) = -12 := by unfold zCast; norm_num
      rw [hcm12]
      have h_d_lt : delta < (-12 / 8 : ℝ) * Rs := by
        have hm := (div_lt_iff₀ hRs).mp h_lo
        linarith
      intro g' hg'
      obtain ⟨hg'_lo, hg'_hi⟩ := abs_le.mp hg'
      by_cases h_over : g' ≤ delta
      · left
        have h1 : 0 ≤ delta - g' := by linarith
        have h2 : delta - g' ≤ Rs / 16 := by linarith
        nlinarith
      · right
        let d1 := g' - delta
        let d2 := u + Rs
        let gap := -Rs - g'
        have hd1 : 0 < d1 := by dsimp [d1]; linarith
        have hd2 : 0 < d2 := by dsimp [d2]; linarith
        have hgap : (7 / 16 : ℝ) * Rs ≤ gap := by dsimp [gap]; linarith
        have h_id : (u - delta) * (u - delta) - (g' - delta) * (g' - delta) =
            (d2 + gap) * (d2 + gap + 2 * d1) := by
          dsimp [d1, d2, gap]; ring
        nlinarith
    · -- Near 带内（-12 ≤ z ≤ 12）：取最近整数 k，使 |g - delta| ≤ Rs / 16，从而 |g' - delta| ≤ Rs / 8！
      obtain ⟨k, hk_lo, hk_hi, hk_sq⟩ := exists_nearest_int_band12F (F := ℝ) z (by linarith) (by linarith)
      refine ⟨k, hk_lo, hk_hi, ?_⟩
      intro g' hg'
      left
      obtain ⟨hg'_lo, hg'_hi⟩ := abs_le.mp hg'
      have h_id : (((zCast k : ℝ) / 8) * Rs - delta) * (((zCast k : ℝ) / 8) * Rs - delta) =
          ((z - zCast k) * (z - zCast k)) * ((Rs * Rs) / 64) := by
        dsimp [z]; field_simp [hRs.ne']; ring
      have h_g_sq : (((zCast k : ℝ) / 8) * Rs - delta) * (((zCast k : ℝ) / 8) * Rs - delta) ≤
          (Rs / 16) * (Rs / 16) := by
        nlinarith [mul_nonneg (show 0 ≤ (1 / 4 : ℝ) - (z - zCast k) * (z - zCast k) by linarith)
          (show 0 ≤ (Rs * Rs) / 64 by positivity)]
      have h_g_abs : |((zCast k : ℝ) / 8) * Rs - delta| ≤ Rs / 16 := by
        by_contra h_gt
        have h_pos : Rs / 16 < |((zCast k : ℝ) / 8) * Rs - delta| := lt_of_not_ge h_gt
        have hm := mul_lt_mul h_pos h_pos.le (by positivity) (abs_nonneg _)
        rw [abs_mul_abs_self] at hm
        linarith
      obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp h_g_abs
      have h1 : -(Rs / 8) ≤ g' - delta := by linarith
      have h2 : g' - delta ≤ Rs / 8 := by linarith
      nlinarith

/-- **微格整胞内含核心几何定理**：
    若 `2`-胖开椭圆 `E` 与基准椭圆 `Es`（`Es.maxAxis ≤ 2 * E.maxAxis`）共享内点 `p`，
    则 `microGrid625 Es` 中必存在格点 `q`，使得围绕 `q` 半宽为 `Es.maxAxis / 16` 的**整个闭小方盒**完全包含于 `E` 内部！ -/
theorem two_fat_grid625_cell_contained (Es E : SemiAxisEllipse2 ℝ) (p : ℝ × ℝ)
    (h2fat : E.isTwoFat) (hR_le : Es.maxAxis ≤ 2 * E.maxAxis)
    (hp_Es : Es.contains p) (hp_E : E.contains p) :
    ∃ q ∈ microGrid625 Es,
      ∀ w : ℝ × ℝ, |w.1 - q.1| ≤ Es.maxAxis / 16 → |w.2 - q.2| ≤ Es.maxAxis / 16 → E.contains w := by
  let Rs := Es.maxAxis
  have hRs : 0 < Rs := Es.maxAxis_pos
  obtain ⟨hux_sq, huy_sq⟩ := Es.coord_offset_lt_maxAxis p hp_Es
  obtain ⟨hR_2a, hR_2b⟩ := E.le_two_axes_of_isTwoFat h2fat
  have ha := E.a_pos; have hb := E.b_pos
  have hRs_4a : Rs * Rs ≤ 16 * (E.a * E.a) := by
    have : Rs ≤ 4 * E.a := by dsimp [Rs]; linarith
    nlinarith
  have hRs_4b : Rs * Rs ≤ 16 * (E.b * E.b) := by
    have : Rs ≤ 4 * E.b := by dsimp [Rs]; linarith
    nlinarith
  unfold SemiAxisEllipse2.isTwoFat SemiAxisEllipse2.isFat at h2fat
  have ha2_4b2 : E.a * E.a ≤ 4 * (E.b * E.b) := by nlinarith [h2fat.1]
  have hb2_4a2 : E.b * E.b ≤ 4 * (E.a * E.a) := by nlinarith [h2fat.2]
  let ux := p.1 - Es.cx; let uy := p.2 - Es.cy
  let dx := E.cx - Es.cx; let dy := E.cy - Es.cy
  obtain ⟨ix, hix_lo, hix_hi, h_cell_x⟩ := one_dim_grid25_cell_dichotomy Rs ux dx hRs hux_sq
  obtain ⟨iy, hiy_lo, hiy_hi, h_cell_y⟩ := one_dim_grid25_cell_dichotomy Rs uy dy hRs huy_sq
  let gx := ((zCast ix : ℝ) / 8) * Rs
  let gy := ((zCast iy : ℝ) / 8) * Rs
  let q : ℝ × ℝ := (Es.cx + gx, Es.cy + gy)
  have hq_mem : q ∈ microGrid625 Es :=
    mem_buildGridRows Es.cx Es.cy Rs offsets25
      (mem_offsets25_of_bounds hix_lo hix_hi) (mem_offsets25_of_bounds hiy_lo hiy_hi)
  refine ⟨q, hq_mem, ?_⟩
  intro w hwx hwy
  let g'x := w.1 - Es.cx
  let g'y := w.2 - Es.cy
  have hgx_diff : |g'x - gx| ≤ Rs / 16 := by
    have : g'x - gx = w.1 - q.1 := by dsimp [g'x, q]; ring
    rwa [this]
  have hgy_diff : |g'y - gy| ≤ Rs / 16 := by
    have : g'y - gy = w.2 - q.2 := by dsimp [g'y, q]; ring
    rwa [this]
  unfold SemiAxisEllipse2.contains at hp_E ⊢
  have hab2_pos : 0 < (E.a * E.a) * (E.b * E.b) := by positivity
  have hp_poly : (ux - dx) * (ux - dx) * (E.b * E.b) + (uy - dy) * (uy - dy) * (E.a * E.a) <
      (E.a * E.a) * (E.b * E.b) := by
    have hm := mul_lt_mul_of_pos_right hp_E hab2_pos
    have hid : (((p.1 - E.cx) / E.a) * ((p.1 - E.cx) / E.a) + ((p.2 - E.cy) / E.b) * ((p.2 - E.cy) / E.b)) *
               ((E.a * E.a) * (E.b * E.b)) =
               (ux - dx) * (ux - dx) * (E.b * E.b) + (uy - dy) * (uy - dy) * (E.a * E.a) := by
      dsimp [ux, uy, dx, dy]; field_simp [ha.ne', hb.ne']; ring
    linarith only [hm, hid]
  suffices hw_poly : (g'x - dx) * (g'x - dx) * (E.b * E.b) + (g'y - dy) * (g'y - dy) * (E.a * E.a) <
      (E.a * E.a) * (E.b * E.b) by
    have hid : (((w.1 - E.cx) / E.a) * ((w.1 - E.cx) / E.a) + ((w.2 - E.cy) / E.b) * ((w.2 - E.cy) / E.b)) *
               ((E.a * E.a) * (E.b * E.b)) =
               (g'x - dx) * (g'x - dx) * (E.b * E.b) + (g'y - dy) * (g'y - dy) * (E.a * E.a) := by
      dsimp [g'x, g'y, dx, dy]; field_simp [ha.ne', hb.ne']; ring
    have hlt : (((w.1 - E.cx) / E.a) * ((w.1 - E.cx) / E.a) + ((w.2 - E.cy) / E.b) * ((w.2 - E.cy) / E.b)) *
               ((E.a * E.a) * (E.b * E.b)) < 1 * ((E.a * E.a) * (E.b * E.b)) := by
      linarith only [hw_poly, hid]
    exact lt_of_mul_lt_mul_right hlt hab2_pos.le
  rcases h_cell_x g'x hgx_diff with hx_near | hx_far <;>
    rcases h_cell_y g'y hgy_diff with hy_near | hy_far
  · -- Near x + Near y：≤ (1/4 + 1/4) a²b² = (1/2) a²b² < a²b²
    have p1 := mul_nonneg (show 0 ≤ (Rs * Rs) / 64 - (g'x - dx) * (g'x - dx) by linarith) (sq_nonneg E.b)
    have p2 := mul_nonneg (show 0 ≤ (Rs * Rs) / 64 - (g'y - dy) * (g'y - dy) by linarith) (sq_nonneg E.a)
    have p3 := mul_nonneg (show 0 ≤ 16 * (E.a * E.a) - Rs * Rs by linarith) (sq_nonneg E.b)
    have p4 := mul_nonneg (show 0 ≤ 16 * (E.b * E.b) - Rs * Rs by linarith) (sq_nonneg E.a)
    nlinarith only [hab2_pos, p1, p2, p3, p4]
  · -- Near x + Far y：损失 (Rs²/64)*b² ≤ (16/256)*Rs²*a²，净赚 (49/256)*Rs²*a²！
    have p1 := mul_nonneg (show 0 ≤ (Rs * Rs) / 64 - (g'x - dx) * (g'x - dx) by linarith) (sq_nonneg E.b)
    have p2 := mul_lt_mul_of_pos_right hy_far (mul_pos ha ha)
    have p3 := mul_nonneg (mul_self_nonneg (ux - dx)) (mul_nonneg hb.le hb.le)
    have p4 := mul_nonneg (mul_nonneg hRs.le hRs.le) (show 0 ≤ 4 * (E.a * E.a) - E.b * E.b by linarith)
    have p5 : 0 < (Rs * Rs) * (E.a * E.a) := by positivity
    linarith only [hp_poly, p1, p2, p3, p4, p5]
  · -- Far x + Near y：对称，(16/256) < (49/256)！
    have p1 := mul_lt_mul_of_pos_right hx_far (mul_pos hb hb)
    have p2 := mul_nonneg (show 0 ≤ (Rs * Rs) / 64 - (g'y - dy) * (g'y - dy) by linarith) (sq_nonneg E.a)
    have p3 := mul_nonneg (mul_self_nonneg (uy - dy)) (mul_nonneg ha.le ha.le)
    have p4 := mul_nonneg (mul_nonneg hRs.le hRs.le) (show 0 ≤ 4 * (E.b * E.b) - E.a * E.a by linarith)
    have p5 : 0 < (Rs * Rs) * (E.b * E.b) := by positivity
    linarith only [hp_poly, p1, p2, p3, p4, p5]
  · -- Far x + Far y：双轴严格净赚！
    have p1 := mul_lt_mul_of_pos_right hx_far (mul_pos hb hb)
    have p2 := mul_lt_mul_of_pos_right hy_far (mul_pos ha ha)
    have p3 : 0 < (Rs * Rs) * (E.b * E.b) := by positivity
    have p4 : 0 < (Rs * Rs) * (E.a * E.a) := by positivity
    linarith only [hp_poly, p1, p2, p3, p4]

/-- 从点表 `allPts` 中拾取第一个落入闭方格 `B_∞(q, h)` 的样本点（至多 1 个点，且必属于 `allPts`） -/
def pickCellSample (q : ℝ × ℝ) (h : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: ps =>
    if |p.1 - q.1| ≤ h ∧ |p.2 - q.2| ≤ h then [p]
    else pickCellSample q h ps

private theorem pickCellSample_spec (q : ℝ × ℝ) (h : ℝ) (allPts : List (ℝ × ℝ)) :
    (pickCellSample q h allPts).length ≤ 1 ∧
    (∀ z ∈ pickCellSample q h allPts, z ∈ allPts ∧ |z.1 - q.1| ≤ h ∧ |z.2 - q.2| ≤ h) ∧
    ((∃ p ∈ allPts, |p.1 - q.1| ≤ h ∧ |p.2 - q.2| ≤ h) →
      ∃ z ∈ pickCellSample q h allPts, |z.1 - q.1| ≤ h ∧ |z.2 - q.2| ≤ h) := by
  induction allPts with
  | nil => simp [pickCellSample]
  | cons p ps ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    unfold pickCellSample
    split_ifs with hp
    · refine ⟨by simp, ?_, ?_⟩
      · intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨List.mem_cons_self .., hp.1, hp.2⟩
      · intro _; exact ⟨p, List.mem_singleton.mpr rfl, hp.1, hp.2⟩
    · refine ⟨ih1, ?_, ?_⟩
      · intro z hz; obtain ⟨h_in, h1, h2⟩ := ih2 z hz
        exact ⟨List.mem_cons_of_mem p h_in, h1, h2⟩
      · rintro ⟨w, hw_in, hw1, hw2⟩
        rcases List.mem_cons.mp hw_in with rfl | h_tail
        · exact False.elim (hp ⟨hw1, hw2⟩)
        · exact ih3 ⟨w, h_tail, hw1, hw2⟩

/-- 样本的闭轴平行包围盒，允许点集共线。 -/
def InSampleBox (ps : List (ℝ × ℝ)) (w : ℝ × ℝ) : Prop :=
  (∃ a ∈ ps, a.1 ≤ w.1) ∧ (∃ b ∈ ps, w.1 ≤ b.1) ∧
  (∃ a ∈ ps, a.2 ≤ w.2) ∧ (∃ b ∈ ps, w.2 ≤ b.2)

theorem mem_sample_box {ps : List (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ ps) : InSampleBox ps z :=
  ⟨⟨z,hz,le_rfl⟩,⟨z,hz,le_rfl⟩,⟨z,hz,le_rfl⟩,⟨z,hz,le_rfl⟩⟩

/-- 仅对输入四点生成的代理圆盘检查覆盖。大圆盘与重椭圆共享样本且其半径
    不超过椭圆内样本跨度时，要求有一个含样本的微格，其与样本包围盒的交包含在椭圆内。
    半宽 δ 的盒内点数上界用于小圆盘分支。 -/
def IsBucketQuasiUniform (δ : ℝ) (κ r : ℕ) (ps : List (ℝ × ℝ)) : Prop :=
  0 < δ ∧
  (∀ x0 y0 : ℝ, (ps.filter (fun p => decide (|p.1 - x0| ≤ δ ∧ |p.2 - y0| ≤ δ))).length ≤ κ) ∧
  (∀ C ∈ candidateDisksFromPts ps, δ ≤ C.maxAxis / 16 →
    ∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat → r ≤ countPtsIn E ps →
    (∃ p ∈ ps, C.contains p ∧ E.contains p) → HasSampleSpan ps E C.maxAxis →
    ∃ q ∈ microGrid625 C,
      (∃ z ∈ ps, |z.1-q.1| ≤ C.maxAxis/16 ∧ |z.2-q.2| ≤ C.maxAxis/16) ∧
      ∀ w : ℝ × ℝ, InSampleBox ps w → |w.1-q.1| ≤ C.maxAxis/16 →
        |w.2-q.2| ≤ C.maxAxis/16 → E.contains w)

private theorem proxy_candidates_mono {s ps : List (ℝ × ℝ)} (h : ∀ p ∈ s, p ∈ ps)
    {C : SemiAxisEllipse2 ℝ} (hC : C ∈ candidateDisksFromPts s) : C ∈ candidateDisksFromPts ps := by
  obtain ⟨u,hu,h₁⟩ := List.mem_flatMap.mp hC
  obtain ⟨v,hv,h₂⟩ := List.mem_flatMap.mp h₁
  obtain ⟨x,hx,h₃⟩ := List.mem_flatMap.mp h₂
  obtain ⟨y,hy,h₄⟩ := List.mem_flatMap.mp h₃
  exact List.mem_flatMap.mpr ⟨u,h _ hu,List.mem_flatMap.mpr ⟨v,h _ hv,
    List.mem_flatMap.mpr ⟨x,h _ hx,List.mem_flatMap.mpr ⟨y,h _ hy,h₄⟩⟩⟩⟩

/-- 由半宽 `δ` 单盒重数 `≤ κ` 自动推出：任何半轴 `R < 16 * δ` 的开圆盘内部至多包含 `256 * κ` 个互异样本点！ -/
private theorem small_disk_pts_le_256_kappa (δ : ℝ) (hδ : 0 < δ) (κ : ℕ) (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (h_pack : ∀ x0 y0 : ℝ, (ps.filter (fun p => decide (|p.1 - x0| ≤ δ ∧ |p.2 - y0| ≤ δ))).length ≤ κ)
    (Cs : SemiAxisEllipse2 ℝ) (h_disk : Cs.a = Cs.b) (h_small : Cs.maxAxis < 16 * δ) :
    (ps.filter (fun p => decide (Cs.contains p))).length ≤ 256 * κ := by
  have hR_eq : Cs.maxAxis = Cs.a := by unfold SemiAxisEllipse2.maxAxis max2F; rw [h_disk]; split_ifs <;> rfl
  have ha_small : Cs.a < 16 * δ := hR_eq ▸ h_small
  -- 用 K × K（取 K = 16，共 256）个半宽 δ 的闭方盒覆盖开正方形；抽象 K 阻断编译期展开 256 元集合
  let cellSet (ij : ℕ × ℕ) : Finset (ℝ × ℝ) :=
    (ps.filter (fun p => decide
      (|p.1 - (Cs.cx - 15 * δ + 2 * (ij.1 : ℝ) * δ)| ≤ δ ∧
       |p.2 - (Cs.cy - 15 * δ + 2 * (ij.2 : ℝ) * δ)| ≤ δ))).toFinset
  have h_cell_card : ∀ ij : ℕ × ℕ, (cellSet ij).card ≤ κ := by
    intro ij
    dsimp only [cellSet]
    rw [List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
    exact h_pack _ _
  have h_1d_cover : ∀ (c0 u : ℝ), |u - c0| < 16 * δ →
      ∃ (i : ℕ), i < 16 ∧ |u - (c0 - 15 * δ + 2 * (i : ℝ) * δ)| ≤ δ := by
    intro c0 u hu
    obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
    let t : ℝ := (u - (c0 - 16 * δ)) / (2 * δ)
    have ht_nn : 0 ≤ t := by dsimp [t]; exact div_nonneg (by linarith) (by positivity)
    have ht_lt : t < 16 := by dsimp [t]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    let kZ := Int.floor t
    have hk_nn : 0 ≤ kZ := Int.floor_nonneg.mpr ht_nn
    have hk_lt16 : kZ < 16 := Int.floor_lt.mpr (by norm_num; exact ht_lt)
    let i : ℕ := kZ.toNat
    have hi_cast : (i : ℝ) = (kZ : ℝ) := by
      have : (kZ : ℤ) = (i : ℤ) := (Int.toNat_of_nonneg hk_nn).symm
      exact_mod_cast this.symm
    have h_fl1 : (i : ℝ) ≤ t := by rw [hi_cast]; exact Int.floor_le t
    have h_fl2 : t < (i : ℝ) + 1 := by rw [hi_cast]; exact Int.lt_floor_add_one t
    have hm1 := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp h_fl1
    have hm2 := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp h_fl2
    have hi_lt16 : i < 16 := (Int.toNat_lt hk_nn).mpr hk_lt16
    refine ⟨i, hi_lt16, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let diskSet : Finset (ℝ × ℝ) := (ps.filter (fun p => decide (Cs.contains p))).toFinset
  have h_gen : ∀ K : ℕ, 16 ≤ K → diskSet.card ≤ (K * K) * κ := by
    intro K hK
    have h_sub_union : diskSet ⊆ ((Finset.range K) ×ˢ (Finset.range K)).biUnion cellSet := by
      intro p hp
      have hp_filt : p ∈ ps.filter (fun p => decide (Cs.contains p)) := List.mem_toFinset.mp hp
      have hp_pair := List.mem_filter.mp hp_filt
      have hp_ps : p ∈ ps := hp_pair.1
      have hp_Cs : Cs.contains p := of_decide_eq_true hp_pair.2
      have h_off := Cs.coord_offset_lt_maxAxis p hp_Cs
      have hx_sq : (p.1 - Cs.cx) * (p.1 - Cs.cx) < Cs.a * Cs.a := hR_eq ▸ h_off.1
      have hy_sq : (p.2 - Cs.cy) * (p.2 - Cs.cy) < Cs.a * Cs.a := hR_eq ▸ h_off.2
      have hx_abs : |p.1 - Cs.cx| < 16 * δ := by
        have h1 : |p.1 - Cs.cx| < Cs.a := by
          by_contra hge
          have h_le : Cs.a ≤ |p.1 - Cs.cx| := le_of_not_gt hge
          have hm := mul_le_mul h_le h_le Cs.a_pos.le (abs_nonneg _)
          rw [abs_mul_abs_self] at hm; linarith
        linarith
      have hy_abs : |p.2 - Cs.cy| < 16 * δ := by
        have h1 : |p.2 - Cs.cy| < Cs.a := by
          by_contra hge
          have h_le : Cs.a ≤ |p.2 - Cs.cy| := le_of_not_gt hge
          have hm := mul_le_mul h_le h_le Cs.a_pos.le (abs_nonneg _)
          rw [abs_mul_abs_self] at hm; linarith
        linarith
      exact (h_1d_cover Cs.cx p.1 hx_abs).elim fun ix ⟨hix, hbx⟩ =>
        (h_1d_cover Cs.cy p.2 hy_abs).elim fun iy ⟨hiy, hby⟩ =>
          Finset.mem_biUnion.mpr ⟨(ix, iy),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hix hK),
              Finset.mem_range.mpr (lt_of_lt_of_le hiy hK)⟩,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp_ps, decide_eq_true ⟨hbx, hby⟩⟩)⟩
    calc diskSet.card
        ≤ (((Finset.range K) ×ˢ (Finset.range K)).biUnion cellSet).card := Finset.card_le_card h_sub_union
      _ ≤ ∑ ij ∈ (Finset.range K) ×ˢ (Finset.range K), (cellSet ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ (Finset.range K) ×ˢ (Finset.range K), κ := Finset.sum_le_sum (fun ij _ => h_cell_card ij)
      _ = (K * K) * κ := by rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
  rw [← List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
  exact h_gen 16 (le_refl 16)

/-- 在上密度条件下，超过小盘容量的重圆盘必进入微格分支。 -/
theorem heavy_disk_radius_lower {δ : ℝ} (hδ : 0 < δ) (κ r : ℕ) (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (hp : ∀ x y : ℝ, (ps.filter (fun p => decide (|p.1-x| ≤ δ ∧ |p.2-y| ≤ δ))).length ≤ κ)
    (hr : 256 * κ < r) (C : SemiAxisEllipse2 ℝ) (hC : C.a = C.b) (h : r ≤ countPtsIn C ps) :
    16*δ ≤ C.maxAxis := by
  by_contra! hs
  have hbound := small_disk_pts_le_256_kappa δ hδ κ ps hd hp C hC hs
  rw [countPts_filter] at h
  omega

/-- 单桶局部核心吸附强网循环：
    - 当最小重圆盘半径 `R* < 16 * δ` 时，直接吸干圆盘内的样本点（至多 `256 * κ ≤ 625 * κ` 个真实样本点）；
    - 当 `R* ≥ 16 * δ` 时，从 `microGrid625 Cs` 的 625 个半宽 `R* / 16 ≥ δ` 母格中各吸附至多 1 个真实样本点！ -/
def directAdsorbTwoFatLoop (δ : ℝ) (allPts : List (ℝ × ℝ)) : ℕ → List (ℝ × ℝ) → ℕ → List (ℝ × ℝ)
  | 0, _, _ => []
  | fuel + 1, remPts, r =>
    if remPts.length < r then []
    else
      let cands := candidateDisksFromPts remPts
      let active := cands.filter (fun C => decide (C.a = C.b ∧ r ≤ countPtsIn C remPts))
      match active with
      | [] => []
      | C0 :: rest =>
        let Cs := pickMinMaxAxis C0 rest
        let localStrong :=
          if Cs.maxAxis < 16 * δ then
            remPts.filter (fun p => decide (Cs.contains p))
          else
            (microGrid625 Cs).flatMap (fun q => pickCellSample q (Cs.maxAxis / 16) allPts)
        let remPts' := remPts.filter (fun p => !decide (Cs.contains p))
        localStrong ++ directAdsorbTwoFatLoop δ allPts fuel remPts' r

def directAdsorbTwoFatStrongNet (δ : ℝ) (ps : List (ℝ × ℝ)) (r : ℕ) : List (ℝ × ℝ) :=
  if r ≤ 1 then ps else directAdsorbTwoFatLoop δ ps ps.length ps r

private theorem countPtsIn_filter_disjoint (Cs E : SemiAxisEllipse2 ℝ) (xs : List (ℝ × ℝ))
    (h_disj : ∀ p ∈ xs, Cs.contains p → ¬ E.contains p) :
    countPtsIn E (xs.filter (fun p => !decide (Cs.contains p))) = countPtsIn E xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have ih' := ih (fun p hp => h_disj p (List.mem_cons_of_mem x hp))
    by_cases hC : Cs.contains x
    · have hE : ¬ E.contains x := h_disj x (List.mem_cons_self ..) hC
      simp only [List.filter, hC, decide_true, Bool.not_true, countPtsIn, hE, ↓reduceIte, zero_add, ih']
    · simp only [List.filter, hC, decide_false, Bool.not_false, countPtsIn, ih']

private theorem directAdsorbTwoFatStrongNet_sound (δ : ℝ) (κ : ℕ) (hκ : 1 ≤ κ)
    (ps : List (ℝ × ℝ)) (hd : ps.Nodup) (r : ℕ) (hr : 0 < r)
    (h_qu : IsBucketQuasiUniform δ κ r ps) :
    let net := directAdsorbTwoFatStrongNet δ ps r
    (∀ z ∈ net, z ∈ ps) ∧
    net.length ≤ 625 * κ * (ps.length / r) ∧
    (∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat → r ≤ countPtsIn E ps → ∃ z ∈ net, E.contains z) := by
  classical
  obtain ⟨hδ_pos, h_pack, h_cov⟩ := h_qu
  unfold directAdsorbTwoFatStrongNet
  by_cases hr1 : r ≤ 1
  · have hr_eq1 : r = 1 := by omega
    simp only [hr1, ↓reduceIte]
    refine ⟨fun z hz => hz, ?_, ?_⟩
    · rw [hr_eq1, Nat.div_one]
      have : 1 ≤ 625 * κ := by omega
      nlinarith
    · intro E _ hcnt
      rw [countPts_filter] at hcnt
      by_contra! hn
      have emp : (ps.filter (fun q => decide (E.contains q))) = [] :=
        List.filter_eq_nil_iff.mpr (by simpa using hn)
      rw [emp] at hcnt; simp at hcnt; omega
  · simp only [hr1, ↓reduceIte]
    have hr2 : 2 ≤ r := by omega
    -- 对 fuel 归纳证明循环体的子集性、基数界与命中保证（保持 `remPts` 是 `ps` 的无重子表）
    suffices h_loop : ∀ (fuel : ℕ) (remPts : List (ℝ × ℝ)),
        remPts.Nodup → (∀ p ∈ remPts, p ∈ ps) → remPts.length ≤ fuel →
        let net := directAdsorbTwoFatLoop δ ps fuel remPts r
        (∀ z ∈ net, z ∈ ps) ∧
        net.length ≤ 625 * κ * (remPts.length / r) ∧
        (∀ E : SemiAxisEllipse2 ℝ, E.isTwoFat →
          r ≤ countPtsIn E ps → r ≤ countPtsIn E remPts → ∃ z ∈ net, E.contains z) by
      obtain ⟨h_sub, h_len, h_hit⟩ := h_loop ps.length ps hd (fun _ h => h) (le_refl _)
      exact ⟨h_sub, h_len, fun E h2 hcnt => h_hit E h2 hcnt hcnt⟩
    intro fuel
    induction fuel with
    | zero =>
      intro remPts _ _ h_fuel
      cases remPts with
      | nil =>
        simp only [directAdsorbTwoFatLoop, List.not_mem_nil, false_implies, implies_true,
          List.length_nil, Nat.zero_div, Nat.mul_zero, le_refl, true_and]
        intro E _ _ hcnt; simp [countPtsIn] at hcnt; omega
      | cons _ _ => simp at h_fuel
    | succ fuel' ih =>
      intro remPts h_nd h_sub_ps h_fuel
      dsimp only [directAdsorbTwoFatLoop]
      split_ifs with h_lt_r
      · refine ⟨by simp, by simp, ?_⟩
        intro E _ _ hcnt_rem
        rw [countPts_filter] at hcnt_rem
        have := List.length_filter_le (fun x => decide (E.contains x)) remPts
        omega
      · let cands := candidateDisksFromPts remPts
        cases h_act : cands.filter (fun C => decide (C.a = C.b ∧ r ≤ countPtsIn C remPts)) with
        | nil =>
          dsimp only
          refine ⟨by simp, by simp, ?_⟩
          intro E _ _ hcnt_rem
          obtain ⟨C, hC_in, hC_eq, hC_cnt, _⟩ := exists_proxy_disk_of_heavy remPts h_nd r hr2 E hcnt_rem
          have hm : C ∈ cands.filter (fun C => decide (C.a = C.b ∧ r ≤ countPtsIn C remPts)) :=
            List.mem_filter.mpr ⟨hC_in, decide_eq_true ⟨hC_eq, hC_cnt⟩⟩
          rw [h_act] at hm; nomatch hm
        | cons C0 rest =>
          dsimp only
          let Cs := pickMinMaxAxis C0 rest
          obtain ⟨hCs_mem, hCs_min⟩ := pickMinMaxAxis_spec C0 rest
          have hCs_act : Cs ∈ cands.filter (fun C => decide (C.a = C.b ∧ r ≤ countPtsIn C remPts)) := by
            rw [h_act]; exact hCs_mem
          obtain ⟨hCs_disk, hCs_heavy⟩ := of_decide_eq_true (List.mem_filter.mp hCs_act).2
          let remPts' := remPts.filter (fun p => !decide (Cs.contains p))
          obtain ⟨h_drop, _⟩ := filter_out_ellipse_counts Cs remPts
          have h_rem_le : remPts'.length + r ≤ remPts.length := by dsimp [remPts']; omega
          have h_div_step : remPts'.length / r + 1 ≤ remPts.length / r := by
            have h1 : (remPts'.length + r) / r = remPts'.length / r + 1 := Nat.add_div_right remPts'.length hr
            have h2 : (remPts'.length + r) / r ≤ remPts.length / r := Nat.div_le_div_right h_rem_le
            omega
          obtain ⟨ih_sub, ih_len, ih_hit⟩ := ih remPts' (List.Pairwise.filter _ h_nd)
            (fun p hp => h_sub_ps p (List.mem_filter.mp hp).1) (by omega)
          let localStrong : List (ℝ × ℝ) :=
            if Cs.maxAxis < 16 * δ then
              remPts.filter (fun p => decide (Cs.contains p))
            else
              (microGrid625 Cs).flatMap (fun q => pickCellSample q (Cs.maxAxis / 16) ps)
          -- 验证 localStrong ⊆ ps 且 localStrong.length ≤ 625 * κ
          have h_loc_sub : ∀ z ∈ localStrong, z ∈ ps := by
            intro z hz
            dsimp only [localStrong] at hz
            split_ifs at hz with h_sm
            · exact h_sub_ps z (List.mem_filter.mp hz).1
            · obtain ⟨q, _, hzq⟩ := List.mem_flatMap.mp hz
              exact ((pickCellSample_spec q (Cs.maxAxis / 16) ps).2.1 z hzq).1
          have h_loc_len : localStrong.length ≤ 625 * κ := by
            dsimp only [localStrong]
            split_ifs with h_sm
            · have h_sub_filt : (remPts.filter (fun p => decide (Cs.contains p))).length ≤
                  (ps.filter (fun p => decide (Cs.contains p))).length := by
                rw [← List.toFinset_card_of_nodup (List.Pairwise.filter _ h_nd),
                    ← List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
                apply Finset.card_le_card
                intro p hp
                rw [List.mem_toFinset, List.mem_filter] at hp ⊢
                exact ⟨h_sub_ps p hp.1, hp.2⟩
              have h_256 := small_disk_pts_le_256_kappa δ hδ_pos κ ps hd h_pack Cs hCs_disk h_sm
              omega
            · have h_fl := flatMap_length_le_mul (microGrid625 Cs)
                (fun q => pickCellSample q (Cs.maxAxis / 16) ps) 1
                (fun q _ => (pickCellSample_spec q (Cs.maxAxis / 16) ps).1)
              rw [microGrid625_length, Nat.mul_one] at h_fl
              nlinarith only [h_fl, hκ]
          refine ⟨?_, ?_, ?_⟩
          · intro z hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact h_loc_sub z h1
            · exact ih_sub z h2
          · rw [List.length_append]
            have h_step_mul : 625 * κ + 625 * κ * (remPts'.length / r) =
                625 * κ * (remPts'.length / r + 1) := by ring
            calc localStrong.length + (directAdsorbTwoFatLoop δ ps fuel' remPts' r).length
                ≤ 625 * κ + 625 * κ * (remPts'.length / r) := Nat.add_le_add h_loc_len ih_len
              _ = 625 * κ * (remPts'.length / r + 1) := h_step_mul
              _ ≤ 625 * κ * (remPts.length / r) := Nat.mul_le_mul_left _ h_div_step
          · intro E hE2 hE_ps hE_rem
            -- 若 E 与 Cs ∩ remPts 有公共样本点 p，本轮 localStrong 必直接以真实样本点命中 E！
            by_cases h_share : ∃ p ∈ remPts, Cs.contains p ∧ E.contains p
            · obtain ⟨p, hp_rem, hp_Cs, hp_E⟩ := h_share
              split_ifs with h_sm
              · refine ⟨p, List.mem_append_left _ (List.mem_filter.mpr ⟨hp_rem, decide_eq_true hp_Cs⟩), hp_E⟩
              · have h_ge_delta : δ ≤ Cs.maxAxis / 16 := by linarith
                obtain ⟨CE,hCE_in,hCE_eq,hCE_cnt,_,a,ha,b,hb,hEa,hEb,hspan⟩ :=
                  proxy_with_span remPts h_nd r hr2 E hE_rem
                have hCE_cons : CE ∈ C0 :: rest := by
                  rw [← h_act]; exact List.mem_filter.mpr ⟨hCE_in, decide_eq_true ⟨hCE_eq,hCE_cnt⟩⟩
                have hs : HasSampleSpan ps E Cs.maxAxis :=
                  ⟨a,h_sub_ps _ ha,b,h_sub_ps _ hb,hEa,hEb,(hCs_min CE hCE_cons).trans hspan⟩
                obtain ⟨q,hq_grid,h_occ,h_cell⟩ := h_cov Cs
                  (proxy_candidates_mono h_sub_ps (List.mem_filter.mp hCs_act).1)
                  h_ge_delta E hE2 hE_ps ⟨p,h_sub_ps _ hp_rem,hp_Cs,hp_E⟩ hs
                obtain ⟨z,hz_pick,hz1,hz2⟩ := (pickCellSample_spec q (Cs.maxAxis/16) ps).2.2 h_occ
                have hzps := ((pickCellSample_spec q (Cs.maxAxis/16) ps).2.1 z hz_pick).1
                exact ⟨z,List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq_grid,hz_pick⟩),
                  h_cell z (mem_sample_box hzps) hz1 hz2⟩
            · -- 若 E 与 Cs ∩ remPts 无任何公共点，则删去 Cs 内部点不改变 E 在 remPts' 中的样本点数！
              have h_cnt_eq : countPtsIn E remPts' = countPtsIn E remPts :=
                countPtsIn_filter_disjoint Cs E remPts (fun p hp hCp hEp => h_share ⟨p, hp, hCp, hEp⟩)
              obtain ⟨z, hz_tail, hEz⟩ := ih_hit E hE2 hE_ps (h_cnt_eq.symm ▸ hE_rem)
              exact ⟨z, List.mem_append_right _ hz_tail, hEz⟩

/-- **定理 32.1a（准均匀局部核吸附 `O(κ(1 + log c) / ε)` 强 ε-网推论——`Finset` 与 `StrongNetAtLeast` 标准形式）**：
    给定非空有限实点集 `P : Finset (ℝ × ℝ)`、胖度 `c ≥ 1`、满足 `c² ≤ 2^M` 的桶数 `M ≥ 1`、
    阈值 `0 < ε ≤ 1`（记整数阈值 `r = ⌈ε |P|⌉₊ ≥ 1`）及密度参数 `κ ≥ 1`：
    若在每个二进桶 `m < M` 重标度映射 `Φ_m(x, y) = (x, (2^m / c) y)` 下，点集满足参数 `(δ m, κ)` 的局部核准均匀条件，
    则必存在由输入样本点直接构成的**真强 ε-网 `N ⊆ P`**，同时命中平面上全体不可数个连续重 `c`-胖开椭圆
    （即满足 `StrongNetAtLeast`），且网点基数满足：
      `N.card ≤ 625 * κ * M * (P.card / ⌈ε * P.card⌉₊)`（从而 `(N.card : ℝ) ≤ 625 * κ * M / ε`）！ -/
theorem quasi_uniform_cfat_strong_net (P : Finset (ℝ × ℝ)) (hne : P.Nonempty)
    (ε : ℝ) (hε_pos : 0 < ε) (_hε_le1 : ε ≤ 1)
    (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (hM : 0 < M) (hcM : c * c ≤ pow2F M)
    (κ : ℕ) (hκ : 1 ≤ κ) (δ : ℕ → ℝ)
    (h_qu : ∀ m < M, ∀ ps : List (ℝ × ℝ), ps.Nodup → ps.toFinset = P →
      IsBucketQuasiUniform (δ m) κ (Nat.ceil (ε * (P.card : ℝ)))
        (ps.map (fun p => (p.1, (pow2F m / c) * p.2)))) :
    let r := Nat.ceil (ε * (P.card : ℝ))
    ∃ N : Finset (ℝ × ℝ),
      StrongNetAtLeast (fun (E : {E : SemiAxisEllipse2 ℝ // E.isFat c}) p => E.val.contains p) ε P N ∧
      N.card ≤ 625 * κ * M * (P.card / r) ∧
      (N.card : ℝ) ≤ (625 * (κ : ℝ) * (M : ℝ)) / ε := by
  classical
  have hc0 : 0 < c := by linarith
  let ps := P.toList
  have h_nd : ps.Nodup := P.nodup_toList
  have h_toF : ps.toFinset = P := P.toList_toFinset
  have h_len : ps.length = P.card := P.length_toList
  let r := Nat.ceil (ε * (P.card : ℝ))
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (mul_pos hε_pos (by exact_mod_cast Finset.card_pos.mpr hne))
  -- 逐桶吸附拼接样本点列表
  have ind_buckets : ∀ k ≤ M,
      ∃ netL : List (ℝ × ℝ),
        (∀ z ∈ netL, z ∈ ps) ∧
        netL.length ≤ 625 * κ * k * (ps.length / r) ∧
        (∀ m < k, ∀ E : SemiAxisEllipse2 ℝ, (pow2F m / c) * E.b ≤ E.a →
          E.a ≤ (2 * (pow2F m / c)) * E.b → r ≤ countPtsIn E ps → ∃ z ∈ netL, E.contains z) := by
    intro k hkM
    induction k with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨prevL, h_p_sub, h_p_len, h_p_hit⟩ := ih (by omega)
      let a : ℝ := pow2F k / c
      have ha : 0 < a := div_pos (pow2F_pos k) hc0
      let up (p : ℝ × ℝ) := (p.1, a * p.2)
      let down (p : ℝ × ℝ) := (p.1, p.2 / a)
      have hinj : Function.Injective up := by
        rintro ⟨x, y⟩ ⟨u, v⟩ h; simpa [up, ha.ne'] using h
      have h_qu_k := h_qu k (by omega) ps h_nd h_toF
      obtain ⟨cur_sub, cur_len, cur_hit⟩ :=
        directAdsorbTwoFatStrongNet_sound (δ k) κ hκ (ps.map up) (h_nd.map hinj) r hr_pos h_qu_k
      let curDown := (directAdsorbTwoFatStrongNet (δ k) (ps.map up) r).map down
      refine ⟨prevL ++ curDown, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact h_p_sub z h1
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
          obtain ⟨p, hp_ps, hp_eq⟩ := List.mem_map.mp (cur_sub q hq)
          have h_inv : down (up p) = p := by
            dsimp [up, down]; exact Prod.ext rfl (mul_div_cancel_left₀ p.2 ha.ne')
          rw [← hp_eq, h_inv]; exact hp_ps
      · simp only [curDown, List.length_append, List.length_map] at cur_len ⊢
        calc prevL.length + (directAdsorbTwoFatStrongNet (δ k) (ps.map up) r).length
            ≤ 625 * κ * k * (ps.length / r) + 625 * κ * (ps.length / r) := Nat.add_le_add h_p_len cur_len
          _ = 625 * κ * (k + 1) * (ps.length / r) := by ring
      · intro m hm E hlo hhi hcnt
        by_cases hmk : m < k
        · obtain ⟨z, hz, hEz⟩ := h_p_hit m hmk E hlo hhi hcnt
          exact ⟨z, List.mem_append_left _ hz, hEz⟩
        · have hmeq : m = k := by omega
          subst hmeq
          obtain ⟨h2, _, hdown⟩ := scaleEllY_isTwoFat_and_iff a ha E hlo hhi
          have hr' := countPtsIn_scaleEllY a ha E ps hlo hhi
          obtain ⟨q, hq, hEq⟩ := cur_hit (scaleEllY a ha E) h2 (by rw [hr']; exact hcnt)
          exact ⟨down q, List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩), (hdown q).mp hEq⟩
  obtain ⟨netL, hL_sub, hL_len, hL_hit⟩ := ind_buckets M (le_refl M)
  let N : Finset (ℝ × ℝ) := netL.toFinset
  have hN_sub : N ⊆ P := by
    intro z hz
    rw [← h_toF, List.mem_toFinset]
    exact hL_sub z (List.mem_toFinset.mp hz)
  have hN_card : N.card ≤ 625 * κ * M * (P.card / r) := by
    rw [← h_len]
    exact le_trans (List.toFinset_card_le netL) hL_len
  have hN_real : (N.card : ℝ) ≤ (625 * (κ : ℝ) * (M : ℝ)) / ε := by
    have h_div_le : ((P.card / r : ℕ) : ℝ) ≤ 1 / ε := by
      have h1 : (P.card / r) * r ≤ P.card := Nat.div_mul_le_self P.card r
      have h1_r : ((P.card / r : ℕ) : ℝ) * (r : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast h1
      have hr_ge : ε * (P.card : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
      have h_mul_eps : ((P.card / r : ℕ) : ℝ) * (ε * (P.card : ℝ)) ≤ (P.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg _)) h1_r
      have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have h_cancel : ((P.card / r : ℕ) : ℝ) * ε ≤ 1 := by
        nlinarith only [h_mul_eps, hP_pos]
      exact (le_div_iff₀ hε_pos).mpr h_cancel
    have h_card_r : (N.card : ℝ) ≤ (625 * (κ : ℝ) * (M : ℝ)) * ((P.card / r : ℕ) : ℝ) := by
      exact_mod_cast hN_card
    calc (N.card : ℝ) ≤ (625 * (κ : ℝ) * (M : ℝ)) * ((P.card / r : ℕ) : ℝ) := h_card_r
      _ ≤ (625 * (κ : ℝ) * (M : ℝ)) * (1 / ε) :=
        mul_le_mul_of_nonneg_left h_div_le (by positivity)
      _ = (625 * (κ : ℝ) * (M : ℝ)) / ε := by ring
  refine ⟨N, ⟨hN_sub, ?_⟩, hN_card, hN_real⟩
  rintro ⟨E, hE_fat⟩ hE_heavy
  -- 将 Finset 过滤计数转为 ps 列表上的 countPtsIn E ps ≥ r
  have h_cnt_eq : (P.filter E.contains).card = countPtsIn E ps := by
    rw [countPts_filter]
    have h_f_eq : P.filter E.contains = (ps.filter (fun x => decide (E.contains x))).toFinset := by
      ext x
      rw [← h_toF]
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rw [h_f_eq, List.toFinset_card_of_nodup (List.Pairwise.filter _ h_nd)]
  have hr_le_cnt : r ≤ countPtsIn E ps := by
    rw [← h_cnt_eq]
    exact Nat.ceil_le.mpr hE_heavy
  obtain ⟨m, hm_lt, hlo, hhi⟩ := dyadic_buckets_cover_cfat c E.a E.b hc0 E.a_pos E.b_pos M hM hE_fat.2 (by
    calc c * E.a ≤ c * (c * E.b) := mul_le_mul_of_nonneg_left hE_fat.1 hc0.le
      _ = (c * c) * E.b := by ring
      _ ≤ pow2F M * E.b := mul_le_mul_of_nonneg_right hcM E.b_pos.le)
  obtain ⟨z, hz_L, hEz⟩ := hL_hit m hm_lt E hlo hhi hr_le_cnt
  exact ⟨z, List.mem_toFinset.mpr hz_L, hEz⟩

end
end EpsNets3D
