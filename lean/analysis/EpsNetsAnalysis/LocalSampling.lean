module

public import EpsNetsAnalysis.Ellipses
public import Mathlib.Data.Int.Interval

@[expose] public section
namespace EpsNets3D
noncomputable section
open scoped Classical

/-- 横轴上从零到 n 的全部整数点。 -/
def horizontalMesh (n : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Icc (0:ℤ) n).image (fun k : ℤ => ((k:ℝ),(0:ℝ)))

theorem horizontalMesh_card (n : ℕ) : (horizontalMesh n).card = n+1 := by
  unfold horizontalMesh
  rw [Finset.card_image_of_injective _ (by intro i j h; have he : (i:ℝ) = (j:ℝ) := congrArg Prod.fst h; exact_mod_cast he),
    Int.card_Icc]
  omega

private theorem mesh_info {n : ℕ} {p : ℝ × ℝ} (h : p ∈ horizontalMesh n) :
    p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ n ∧ ∃ k : ℤ, p.1 = k := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  exact ⟨rfl,by change 0 ≤ (k:ℝ); exact_mod_cast hl,by change (k:ℝ) ≤ n; exact_mod_cast hu,k,rfl⟩

private theorem box_on_row {n : ℕ} {ps : List (ℝ × ℝ)} (hh : ps.toFinset = horizontalMesh n)
    {w : ℝ × ℝ} (hw : InSampleBox ps w) : w.2 = 0 := by
  obtain ⟨_,_,⟨a,ha,hl⟩,b,hb,hu⟩ := hw
  have hy {p : ℝ × ℝ} (hp : p ∈ ps) : p.2 = 0 :=
    (mesh_info (hh ▸ List.mem_toFinset.mpr hp)).1
  rw [hy ha] at hl; rw [hy hb] at hu; exact le_antisymm hu hl

private theorem row_packing {n : ℕ} {ps : List (ℝ × ℝ)} (hd : ps.Nodup)
    (hh : ps.toFinset = horizontalMesh n) (x y : ℝ) :
    (ps.filter (fun p => decide (|p.1-x| ≤ 1 ∧ |p.2-y| ≤ 1))).length ≤ 3 := by
  let k := ⌊x⌋
  let T := (Finset.Icc (k-1) (k+1)).image (fun j : ℤ => ((j:ℝ),(0:ℝ)))
  rw [← List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
  apply le_trans (Finset.card_le_card (t:=T) ?_)
  · calc T.card ≤ (Finset.Icc (k-1) (k+1)).card := Finset.card_image_le
         _ = 3 := by rw [Int.card_Icc]; omega
  intro p hp
  obtain ⟨hp',hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  obtain ⟨hy,_,_,j,hj⟩ := mesh_info (hh ▸ List.mem_toFinset.mpr hp')
  obtain ⟨hl,hu⟩ := abs_le.mp (of_decide_eq_true hb).1
  have hk1 : (k:ℝ) ≤ x := Int.floor_le x
  have hk2 : x < (k:ℝ)+1 := Int.lt_floor_add_one x
  have hlow : (k:ℝ)-1 ≤ j := by linarith
  have hhi : (j:ℝ) < (k:ℝ)+2 := by linarith
  have hji : j < k+2 := by exact_mod_cast hhi
  exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow,by omega⟩,
    Prod.ext hj.symm hy.symm⟩

private theorem nearest_integer (x : ℝ) : ∃ i : ℤ, |(i:ℝ)-x| ≤ 1/2 := by
  refine ⟨⌊x+1/2⌋,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Int.lt_floor_add_one (x+1/2)]
  · linarith [Int.floor_le (x+1/2)]

private theorem nearest_grid_coord (R c x : ℝ) (hR : 0 < R) (hx : |x-c| ≤ 5*R/4) :
    ∃ i ∈ offsets25, |c + (zCast i / 8)*R-x| ≤ R/16 := by
  let t := (x-c)*8/R
  obtain ⟨i,hi⟩ := nearest_integer t
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  have ht : -10 ≤ t ∧ t ≤ 10 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    exact ⟨(le_div_iff₀ hR).mpr (by linarith),(div_le_iff₀ hR).mpr (by linarith)⟩
  have hil : (-12:ℝ) ≤ i := by linarith [ht.1]
  have hiu : (i:ℝ) ≤ 12 := by linarith [ht.2]
  refine ⟨i,mem_offsets25_of_bounds (by exact_mod_cast hil) (by exact_mod_cast hiu),?_⟩
  change |c + (i:ℝ)/8*R-x| ≤ R/16
  have htR : t*R = (x-c)*8 := div_mul_cancel₀ _ hR.ne'
  have h1 := mul_le_mul_of_nonneg_right hl hR.le
  have h2 := mul_le_mul_of_nonneg_right hu hR.le
  rw [sub_mul,htR] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem nearest_microcell (C : SemiAxisEllipse2 ℝ) (x y : ℝ)
    (hx : |x-C.cx| ≤ 5*C.maxAxis/4) (hy : |y-C.cy| ≤ 5*C.maxAxis/4) :
    ∃ q ∈ microGrid625 C, |q.1-x| ≤ C.maxAxis/16 ∧ |q.2-y| ≤ C.maxAxis/16 := by
  obtain ⟨i,hi,hx'⟩ := nearest_grid_coord _ _ _ C.maxAxis_pos hx
  obtain ⟨j,hj,hy'⟩ := nearest_grid_coord _ _ _ C.maxAxis_pos hy
  exact ⟨_,mem_buildGridRows C.cx C.cy C.maxAxis offsets25 hi hj,hx',hy'⟩

private theorem coord_le_radius (C : SemiAxisEllipse2 ℝ) {p : ℝ × ℝ} (hp : C.contains p) :
    |p.1-C.cx| ≤ C.maxAxis ∧ |p.2-C.cy| ≤ C.maxAxis := by
  have f (x : ℝ) (h : x*x < C.maxAxis*C.maxAxis) : |x| ≤ C.maxAxis := by
    by_contra! hh
    have hm := mul_self_lt_mul_self C.maxAxis_pos.le hh
    rw [abs_mul_abs_self] at hm; linarith
  exact ⟨f _ (C.coord_offset_lt_maxAxis p hp).1,f _ (C.coord_offset_lt_maxAxis p hp).2⟩

/-- 椭圆在一条水平直线上的截面是区间。 -/
private theorem row_interval (E : SemiAxisEllipse2 ℝ) {l x u y : ℝ}
    (hl : E.contains (l,y)) (hu : E.contains (u,y)) (hlx : l ≤ x) (hxu : x ≤ u) :
    E.contains (x,y) := by
  let f (t : ℝ) := (t-E.cx)/E.a
  have h1 : f l ≤ f x := div_le_div_of_nonneg_right (by linarith) E.a_pos.le
  have h2 : f x ≤ f u := div_le_div_of_nonneg_right (by linarith) E.a_pos.le
  let v := (y-E.cy)/E.b
  change f l*f l+v*v<1 at hl
  change f u*f u+v*v<1 at hu
  change f x*f x+v*v<1
  by_cases hx : 0 ≤ f x
  · have := mul_self_le_mul_self hx h2; linarith
  · nlinarith [mul_nonneg (show 0 ≤ f x-f l by linarith) (show 0 ≤ -(f l+f x) by linarith)]

/-- 所有水平连续整数点列均满足局部覆盖，κ=3 不依赖点数或重阈值。 -/
theorem horizontalMesh_quasi_uniform (n r : ℕ) (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (hh : ps.toFinset = horizontalMesh n) : IsBucketQuasiUniform 1 3 r ps := by
  refine ⟨one_pos,row_packing hd hh,?_⟩
  intro C _ hlarge E _ _ hshare hspan
  obtain ⟨p,hp,hCp,hEp⟩ := hshare
  obtain ⟨a,ha,b,hb,hEa,hEb,hs⟩ := hspan
  have info {v : ℝ × ℝ} (hv : v ∈ ps) := mesh_info (hh ▸ List.mem_toFinset.mpr hv)
  rw [(info ha).1,(info hb).1,sub_self,abs_zero,max_eq_left (abs_nonneg _)] at hs
  let R := C.maxAxis
  have hR : 0 < R := C.maxAxis_pos
  have hcs := coord_le_radius C hCp
  obtain ⟨hpx,hpx'⟩ := abs_le.mp hcs.1
  have hfar : (p.1+R/2 ≤ a.1 ∨ p.1+R/2 ≤ b.1) ∨ (a.1 ≤ p.1-R/2 ∨ b.1 ≤ p.1-R/2) := by
    change R ≤ |b.1-a.1| at hs
    by_contra! h
    rcases le_or_gt 0 (b.1-a.1) with hpos|hneg
    · rw [abs_of_nonneg hpos] at hs; grind
    · rw [abs_of_neg hneg] at hs; grind
  have band : ∃ l ∈ ps, ∃ u ∈ ps, ∃ t : ℝ, E.contains l ∧ E.contains u ∧
      l.1 ≤ t-R/8 ∧ t+R/8 ≤ u.1 ∧ |t-C.cx| ≤ 5*R/4 := by
    change -R ≤ _ at hpx; change _ ≤ R at hpx'
    rcases hfar with (h|h)|(h|h)
    · exact ⟨p,hp,a,ha,p.1+R/4,hEp,hEa,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨p,hp,b,hb,p.1+R/4,hEp,hEb,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨a,ha,p,hp,p.1-R/4,hEa,hEp,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨b,hb,p,hp,p.1-R/4,hEb,hEp,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨l,hl,u,hu,t,hEl,hEu,hlo,hhi,ht⟩ := band
  have hcy := hcs.2; rw [(info hp).1] at hcy
  obtain ⟨q,hq,hqt,hqy⟩ := nearest_microcell C t 0 ht (hcy.trans (by change R ≤ 5*R/4; linarith))
  have interval (x : ℝ) (hx : |x-q.1| ≤ R/16) : l.1 ≤ x ∧ x ≤ u.1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    obtain ⟨h3,h4⟩ := abs_le.mp hqt; change - (R/16) ≤ _ at h3; change _ ≤ R/16 at h4
    exact ⟨by linarith,by linarith⟩
  have hqy' : |0-q.2| ≤ R/16 := by simpa only [abs_sub_comm 0 q.2] using hqy
  obtain ⟨i,hi⟩ := nearest_integer q.1
  have hix : |(i:ℝ)-q.1| ≤ R/16 := hi.trans (by change 1 ≤ R/16 at hlarge; linarith)
  obtain ⟨hil,hiu⟩ := interval _ hix
  have hmem : ((i:ℝ),(0:ℝ)) ∈ horizontalMesh n := Finset.mem_image.mpr ⟨i,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast (info hl).2.1.trans hil,by exact_mod_cast hiu.trans (info hu).2.2.1⟩,rfl⟩
  refine ⟨q,hq,⟨_,List.mem_toFinset.mp (hh.symm ▸ hmem),hix,hqy'⟩,?_⟩
  rintro ⟨x,y⟩ hw hx _
  obtain rfl : y = 0 := box_on_row hh hw
  have he₁ : E.contains (l.1,0) := (info hl).1 ▸ hEl
  have he₂ : E.contains (u.1,0) := (info hu).1 ▸ hEu
  exact row_interval E he₁ he₂ (interval x hx).1 (interval x hx).2

/-- 各纵向重标度均保持横轴整数网格，由主定理直接得到全族强网。 -/
theorem horizontalMesh_strong_net (n : ℕ) (ε c : ℝ) (hε : 0 < ε) (he1 : ε ≤ 1)
    (hc : 1 ≤ c) (M : ℕ) (hm : 0 < M) (hcM : c*c ≤ pow2F M) :
    ∃ N : Finset (ℝ × ℝ),
      StrongNetAtLeast (fun (E : {E : SemiAxisEllipse2 ℝ // E.isFat c}) p => E.val.contains p)
        ε (horizontalMesh n) N ∧ (N.card:ℝ) ≤ 625*3*M/ε := by
  have hne := Finset.card_pos.mp (show 0 < (horizontalMesh n).card by rw [horizontalMesh_card]; omega)
  obtain ⟨N,hN,_,hb⟩ := quasi_uniform_cfat_strong_net (horizontalMesh n) hne ε hε he1
    c hc M hm hcM 3 (by decide) (fun _ => 1) (by
      intro m _ ps hd hh
      have hmap : ps.map (fun p => (p.1,pow2F m/c*p.2)) = ps := by
        conv_rhs => rw [← List.map_id ps]
        apply List.map_congr_left
        intro p hp
        have hy := (mesh_info (hh ▸ List.mem_toFinset.mpr hp)).1
        apply Prod.ext <;> simp [hy]
      rw [hmap]; exact horizontalMesh_quasi_uniform _ _ _ hd hh)
  exact ⟨N,hN,hb⟩

/-- 从 0 到 n 的整数实坐标。 -/
def meshCoords (n : ℕ) : Finset ℝ := (Finset.Icc (0:ℤ) n).image fun i : ℤ => (i:ℝ)

/-- 二维整数方格，包括四条边上的点。 -/
def squareMesh (n : ℕ) : Finset (ℝ × ℝ) := meshCoords n ×ˢ meshCoords n

theorem squareMesh_card (n : ℕ) : (squareMesh n).card = (n+1)^2 := by
  have h : (meshCoords n).card = n+1 := by
    unfold meshCoords
    rw [Finset.card_image_of_injective _ Int.cast_injective,Int.card_Icc]; omega
  simp [squareMesh, h, pow_two]

private theorem coord_mem {n : ℕ} {i : ℤ} (hl : 0 ≤ i) (hu : i ≤ n) : (i:ℝ) ∈ meshCoords n :=
  Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hl,hu⟩,rfl⟩

private theorem coord_info {n : ℕ} {x : ℝ} (h : x ∈ meshCoords n) :
    0 ≤ x ∧ x ≤ n ∧ ∃ i : ℤ, x = i := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
  exact ⟨by exact_mod_cast l,by exact_mod_cast u,i,rfl⟩

private def threeCoords (x : ℝ) : Finset ℝ :=
  (Finset.Icc (⌊x⌋-1) (⌊x⌋+1)).image fun i : ℤ => (i:ℝ)

private theorem threeCoords_card (x : ℝ) : (threeCoords x).card ≤ 3 := by
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]; omega

private theorem threeCoords_mem {x t : ℝ} (h : |t-x| ≤ 1) (hi : ∃ i : ℤ, t = i) :
    t ∈ threeCoords x := by
  obtain ⟨i,rfl⟩ := hi
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h1 : ((⌊x⌋:ℤ):ℝ)-1 ≤ i := by linarith [Int.floor_le x]
  have h2 : (i:ℝ) < (⌊x⌋:ℤ)+2 := by linarith [Int.lt_floor_add_one x]
  have h3 : i < ⌊x⌋+2 := by exact_mod_cast h2
  exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,by omega⟩,rfl⟩

private theorem square_packing {n : ℕ} {ps : List (ℝ × ℝ)} (hd : ps.Nodup)
    (hp : ps.toFinset = squareMesh n) (x y : ℝ) :
    (ps.filter (fun p => decide (|p.1-x| ≤ 1 ∧ |p.2-y| ≤ 1))).length ≤ 9 := by
  rw [← List.toFinset_card_of_nodup (List.Pairwise.filter _ hd)]
  apply le_trans (Finset.card_le_card (t:=threeCoords x ×ˢ threeCoords y) ?_)
  · rw [Finset.card_product]; exact Nat.mul_le_mul (threeCoords_card x) (threeCoords_card y)
  intro p hh
  obtain ⟨h,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hh)
  have hgrid : p ∈ squareMesh n := hp ▸ List.mem_toFinset.mpr h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hgrid
  exact Finset.mem_product.mpr ⟨threeCoords_mem (of_decide_eq_true hb).1 (coord_info hx).2.2,
    threeCoords_mem (of_decide_eq_true hb).2 (coord_info hy).2.2⟩

private theorem col_interval (E : SemiAxisEllipse2 ℝ) {l y u x : ℝ}
    (hl : E.contains (x,l)) (hu : E.contains (x,u)) (hly : l ≤ y) (hyu : y ≤ u) :
    E.contains (x,y) := by
  let F : SemiAxisEllipse2 ℝ := ⟨E.cy,E.cx,E.b,E.a,E.b_pos,E.a_pos⟩
  have swap (t : ℝ) : F.contains (t,x) ↔ E.contains (x,t) := by
    dsimp [F,SemiAxisEllipse2.contains]; rw [add_comm]
  exact (swap y).mp (row_interval F ((swap l).mpr hl) ((swap u).mpr hu) hly hyu)

/-- 方格至多漏一个点时，椭圆包含距边界一格的整个内方形。 -/
private theorem square_inner {n r : ℕ} {ps : List (ℝ × ℝ)} (hd : ps.Nodup)
    (hh : ps.toFinset = squareMesh n) (hr : ps.length ≤ r+1) (E : SemiAxisEllipse2 ℝ)
    (hE : r ≤ countPtsIn E ps) {x y : ℝ} (hxl : 1 ≤ x) (hxu : x ≤ (n:ℝ)-1)
    (hyl : 1 ≤ y) (hyu : y ≤ (n:ℝ)-1) : E.contains (x,y) := by
  let P := ps.toFinset
  have hcount := Finset.card_filter_add_card_filter_not (s:=P) E.contains
  have hlen : P.card = ps.length := List.toFinset_card_of_nodup hd
  rw [countPtsIn_card_filter E ps hd] at hE
  have hmiss : (P.filter (fun z => ¬ E.contains z)).card ≤ 1 := by dsimp only [P] at *; omega
  have two {a b : ℝ × ℝ} (ha : a ∈ squareMesh n) (hb : b ∈ squareMesh n) (hne : a ≠ b) :
      E.contains a ∨ E.contains b := by
    by_contra! h
    have hbad := Finset.one_lt_card.mpr (show ∃ a ∈ P.filter (fun z => ¬ E.contains z),
        ∃ b ∈ P.filter (fun z => ¬ E.contains z), a ≠ b from
      ⟨a,Finset.mem_filter.mpr ⟨by simpa [P,hh] using ha,h.1⟩,b,Finset.mem_filter.mpr ⟨by simpa [P,hh] using hb,h.2⟩,hne⟩)
    omega
  have core (i j : ℤ) (il : 1 ≤ i) (iu : i ≤ (n:ℤ)-1) (jl : 0 ≤ j) (ju : j ≤ n) :
      E.contains ((i:ℝ),(j:ℝ)) := by
    have hp : ((i:ℝ),(j:ℝ)) ∈ squareMesh n :=
      Finset.mem_product.mpr ⟨coord_mem (by omega) (by omega),coord_mem jl ju⟩
    by_contra hi
    have neigh (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) (hne : i ≠ k) : E.contains ((k:ℝ),(j:ℝ)) := by
      apply (two hp (Finset.mem_product.mpr ⟨coord_mem hk hkn,coord_mem jl ju⟩) ?_).resolve_left hi
      intro e; have hh' : (i:ℝ) = k := congrArg Prod.fst e; exact hne (by exact_mod_cast hh')
    exact hi (row_interval E (neigh (i-1) (by omega) (by omega) (by omega))
      (neigh (i+1) (by omega) (by omega) (by omega)) (by exact_mod_cast (show i-1 ≤ i by omega))
      (by exact_mod_cast (show i ≤ i+1 by omega)))
  have hn : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have row (j : ℤ) (jl : 0 ≤ j) (ju : j ≤ n) : E.contains (x,(j:ℝ)) := by
    apply row_interval E (core 1 j (by omega) (by omega) jl ju)
      (core ((n:ℤ)-1) j (by omega) (by omega) jl ju)
    · simpa using hxl
    · simpa using hxu
  exact col_interval E (row 0 (by omega) (by omega)) (row n (by omega) (by omega))
    (by simp; linarith) (by simp; linarith)

/-- 在两个方向把格心移入内方形；移动距离至多为 R/4。 -/
private theorem inward_coord {n p c R : ℝ} (hl : 0 ≤ p) (hu : p ≤ n)
    (hR : 16 ≤ R) (hRn : R ≤ n) (hc : |p-c| ≤ R) :
    ∃ t : ℝ, |t-c| ≤ 5*R/4 ∧ 1 ≤ t-R/8 ∧ t+R/8 ≤ n-1 := by
  let t := max (1+R/8) (min p (n-1-R/8))
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  refine ⟨t,?_,?_,?_⟩ <;> dsimp [t] <;> rcases le_total p (n-1-R/8) with h|h
  all_goals first | rw [min_eq_left h] | rw [min_eq_right h]
  all_goals simp only [max_def]
  all_goals split_ifs
  all_goals first | (apply abs_le.mpr; constructor <;> linarith) | linarith

/-- 任意大小二维整数方格在至多允许漏一个样本的阈值下，满足同一局部条件，κ=9。 -/
theorem squareMesh_quasi_uniform (n r : ℕ) (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (hh : ps.toFinset = squareMesh n) (hr : ps.length ≤ r+1) : IsBucketQuasiUniform 1 9 r ps := by
  refine ⟨one_pos,square_packing hd hh,?_⟩
  intro C _ hlarge E _ hE hshare hspan
  obtain ⟨p,hp,hCp,_⟩ := hshare
  obtain ⟨a,ha,b,hb,_,_,hs⟩ := hspan
  have info {v : ℝ × ℝ} (h : v ∈ ps) := Finset.mem_product.mp
    (show v ∈ squareMesh n from hh ▸ List.mem_toFinset.mpr h)
  have bound {i j : ℝ} (hi : i ∈ meshCoords n) (hj : j ∈ meshCoords n) : |i-j| ≤ n :=
    abs_le.mpr ⟨by linarith [(coord_info hi).1,(coord_info hj).2.1],
      by linarith [(coord_info hi).2.1,(coord_info hj).1]⟩
  have hrn := hs.trans (max_le (bound (info hb).1 (info ha).1) (bound (info hb).2 (info ha).2))
  have hR : 16 ≤ C.maxAxis := by linarith
  have hc := coord_le_radius C hCp
  obtain ⟨tx,hx,xl,xu⟩ := inward_coord (coord_info (info hp).1).1 (coord_info (info hp).1).2.1 hR hrn hc.1
  obtain ⟨ty,hy,yl,yu⟩ := inward_coord (coord_info (info hp).2).1 (coord_info (info hp).2).2.1 hR hrn hc.2
  obtain ⟨q,hq,hqx,hqy⟩ := nearest_microcell C tx ty hx hy
  have between {v t q' : ℝ} (hl : 1 ≤ t-C.maxAxis/8) (hu : t+C.maxAxis/8 ≤ (n:ℝ)-1)
      (h1 : |q'-t| ≤ C.maxAxis/16) (h2 : |v-q'| ≤ C.maxAxis/16) : 1 ≤ v ∧ v ≤ (n:ℝ)-1 := by
    obtain ⟨l,u⟩ := abs_le.mp h1; obtain ⟨l',u'⟩ := abs_le.mp h2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨i,hi⟩ := nearest_integer q.1; obtain ⟨j,hj⟩ := nearest_integer q.2
  have hstep : (1:ℝ)/2 ≤ C.maxAxis/16 := by linarith
  have xi := between xl xu hqx (hi.trans hstep); have yj := between yl yu hqy (hj.trans hstep)
  have memcoord {k : ℤ} (bounds : 1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ (n:ℝ)-1) : (k:ℝ) ∈ meshCoords n :=
    coord_mem (by exact_mod_cast (show (0:ℝ) ≤ k by linarith [bounds.1]))
      (by exact_mod_cast (show (k:ℝ) ≤ n by linarith [bounds.2]))
  have havePt : ((i:ℝ),(j:ℝ)) ∈ squareMesh n := Finset.mem_product.mpr ⟨memcoord xi,memcoord yj⟩
  refine ⟨q,hq,⟨_,List.mem_toFinset.mp (hh.symm ▸ havePt),hi.trans hstep,hj.trans hstep⟩,?_⟩
  intro w _ h₁ h₂
  have xw := between xl xu hqx h₁; have yw := between yl yu hqy h₂
  exact square_inner hd hh hr E hE xw.1 xw.2 yw.1 yw.2

/-- c=1 的唯一桶保持方格本身；在可漏一个点的非严格重阈值下，强网定理可直接实例化。 -/
theorem squareMesh_disk_strong_net (n : ℕ) (ε : ℝ) (hε : 0 < ε) (he1 : ε ≤ 1)
    (hr : (squareMesh n).card ≤ Nat.ceil (ε*(squareMesh n).card)+1) :
    ∃ N : Finset (ℝ × ℝ),
      StrongNetAtLeast (fun (E : {E : SemiAxisEllipse2 ℝ // E.isFat 1}) p => E.val.contains p)
        ε (squareMesh n) N ∧ (N.card:ℝ) ≤ 5625/ε := by
  have hne := Finset.card_pos.mp (show 0 < (squareMesh n).card by rw [squareMesh_card]; positivity)
  obtain ⟨N,hN,_,hb⟩ := quasi_uniform_cfat_strong_net (squareMesh n) hne ε hε he1
    1 le_rfl 1 (by decide) (by norm_num [pow2F]) 9 (by decide) (fun _ => 1) (by
      intro m hm ps hd hh
      have hzero : m = 0 := by omega
      subst m
      have hmap : ps.map (fun p => (p.1,pow2F 0 / (1:ℝ)*p.2)) = ps := by simp [pow2F]
      rw [hmap]
      apply squareMesh_quasi_uniform _ _ _ hd hh
      simpa [← hh,List.toFinset_card_of_nodup hd] using hr)
  exact ⟨N,hN,by convert hb using 1; norm_num⟩

private theorem square_coord_bounds {n : ℕ} {ps : List (ℝ × ℝ)}
    (hh : ps.toFinset = squareMesh n) {p : ℝ × ℝ} (hp : p ∈ ps.toFinset) :
    (0 ≤ p.1 ∧ p.1 ≤ n) ∧ (0 ≤ p.2 ∧ p.2 ≤ n) := by
  rw [hh] at hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  exact ⟨⟨(coord_info hx).1,(coord_info hx).2.1⟩,⟨(coord_info hy).1,(coord_info hy).2.1⟩⟩

/-- 在 65×65 的方格上允许漏一点，确有重代理盘，且每一个重代理盘都须走大盘分支。 -/
theorem squareMesh_large_proxy_round (ps : List (ℝ × ℝ)) (hd : ps.Nodup)
    (hh : ps.toFinset = squareMesh 64) :
    (∃ C ∈ candidateDisksFromPts ps, C.a = C.b ∧ 4224 ≤ countPtsIn C ps) ∧
    (∀ C : SemiAxisEllipse2 ℝ, C.a = C.b → 4224 ≤ countPtsIn C ps → 16 ≤ C.maxAxis) := by
  let E : SemiAxisEllipse2 ℝ := ⟨32,32,64,64,by norm_num,by norm_num⟩
  have sq (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 64) : ((x-32)/64)*((x-32)/64) ≤ 1/4 := by
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  have hfull : (ps.toFinset.filter E.contains) = ps.toFinset := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := square_coord_bounds (n:=64) hh hp
    change (p.1-32)/64*((p.1-32)/64)+(p.2-32)/64*((p.2-32)/64)<1
    linarith [sq _ hx₁ hx₂,sq _ hy₁ hy₂]
  have hE : 4224 ≤ countPtsIn E ps := by
    rw [countPtsIn_card_filter E ps hd,hfull,hh,squareMesh_card]; decide
  obtain ⟨C,hmem,heq,hcount,_⟩ := exists_proxy_disk_of_heavy ps hd 4224 (by decide) E hE
  refine ⟨⟨C,hmem,heq,hcount⟩,?_⟩
  intro B hB h
  simpa using heavy_disk_radius_lower (δ:=1) one_pos 9 4224 ps hd (square_packing hd hh)
    (by decide) B hB h

end
end EpsNets3D
