module

public import EpsNetsAnalysis.Incidence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EpsNets3D
noncomputable section
open Finset Submodule
open scoped RealInnerProductSpace BigOperators Classical
abbrev LiftSpace := EuclideanSpace ℝ (Fin 5)

private theorem three_extreme_independent (v : Fin 3 → LiftSpace)
    (sep : ∀ i j, i ≠ j → ∃ w : LiftSpace,
        ⟪v i,w⟫ = 0 ∧ 0 < ⟪v j,w⟫ ∧ ∀ k, 0 ≤ ⟪v k,w⟫) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have ev (w : LiftSpace) :
      f 0*⟪v 0,w⟫ + f 1*⟪v 1,w⟫ + f 2*⟪v 2,w⟫ = 0 := by
    have he := congrArg (fun t : LiftSpace => ⟪t,w⟫) h
    simpa [sum_inner, inner_add_left, real_inner_smul_left, Fin.sum_univ_three, add_assoc] using he
  have step (i j k : Fin 3) (hne : i ≠ j)
      (hh : ∀ w : LiftSpace, f i*⟪v i,w⟫ + f j*⟪v j,w⟫ + f k*⟪v k,w⟫ = 0) :
      (0 < f j → f k < 0) ∧ (f j < 0 → 0 < f k) := by
    obtain ⟨w,hi,hj,hk⟩ := sep i j hne
    have hz := hh w; rw [hi,mul_zero,zero_add] at hz
    constructor <;> intro hp <;> by_contra! hn
    · linarith [mul_pos hp hj, mul_nonneg hn (hk k)]
    · linarith [mul_neg_of_neg_of_pos hp hj, mul_nonpos_of_nonpos_of_nonneg hn (hk k)]
  have a := step 0 1 2 (by decide) ev
  have b := step 1 2 0 (by decide) (fun w => by linarith only [ev w])
  have c := step 2 0 1 (by decide) (fun w => by linarith only [ev w])
  intro i
  fin_cases i <;> grind

private theorem rank_five_excludes (u v : Fin 3 → LiftSpace)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hz : ∀ i j, ⟪u i,v j⟫ = 0) : False := by
  let S := span ℝ (Set.range u)
  have hsub : span ℝ (Set.range v) ≤ Sᗮ := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (S.mem_orthogonal _).mpr
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hz i j
    | zero => simp
    | add x y hx hy h1 h2 => simp [inner_add_left,h1,h2]
    | smul r x hx h => simp [real_inner_smul_left,h]
  have h1 : Module.finrank ℝ S = 3 := by simpa [S] using (finrank_span_eq_card hu)
  have h2 : Module.finrank ℝ (span ℝ (Set.range v)) = 3 := by simpa using (finrank_span_eq_card hv)
  have h3 := Submodule.finrank_mono hsub
  have h4 := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h4
  omega

/-- 五维齐次坐标中的支撑迹。附加常数坐标可表示实四维的仿射支撑超平面。 -/
def supportTrace {n : ℕ} (U : Fin n → LiftSpace) (w : LiftSpace) : Finset (Fin n) :=
  univ.filter fun i => ⟪U i,w⟫ = 0

/-- 每对不同顶点可由非负支撑形式分开时，互不包含的支撑迹不含 K₃,₃。 -/
theorem support_traces_k33 {n m : ℕ} (U : Fin n → LiftSpace) (W : Fin m → LiftSpace)
    (pointSep : ∀ i j, i ≠ j → ∃ w : LiftSpace, ⟪U i,w⟫ = 0 ∧
      0 < ⟪U j,w⟫ ∧ ∀ k, 0 ≤ ⟪U k,w⟫)
    (nonneg : ∀ e i, 0 ≤ ⟪U i,W e⟫)
    (anti : ∀ e f, e ≠ f → ¬ supportTrace U (W e) ⊆ supportTrace U (W f)) :
    ∀ T ∈ (univ : Finset (Fin m)).powersetCard 3,
      (univ.filter (fun i => ∀ e ∈ T, i ∈ supportTrace U (W e))).card ≤ 2 := by
  classical
  intro T hT
  by_contra! hbad
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hbad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp
    (show 2 < T.card by have := (Finset.mem_powersetCard.mp hT).2; omega)
  let p : Fin 3 → Fin n := ![x,y,z]
  let e : Fin 3 → Fin m := ![a,b,c]
  have hp : Function.Injective p := by intro i j; fin_cases i <;> fin_cases j <;> simp_all [p,ne_comm]
  have he : Function.Injective e := by intro i j; fin_cases i <;> fin_cases j <;> simp_all [e,ne_comm]
  apply rank_five_excludes (fun i => U (p i)) (fun j => W (e j))
  · apply three_extreme_independent
    intro i j h
    obtain ⟨w,hi,hj,hk⟩ := pointSep (p i) (p j) (fun eq => h (hp eq))
    exact ⟨w,hi,hj,fun l => hk (p l)⟩
  · apply three_extreme_independent
    intro i j hij
    obtain ⟨k,hi,hj⟩ := Finset.not_subset.mp (anti (e i) (e j) (fun hh => hij (he hh)))
    have h0 := (Finset.mem_filter.mp hi).2
    have hne : ⟪U k,W (e j)⟫ ≠ 0 := by simpa [supportTrace] using hj
    refine ⟨U k, ?_, ?_, ?_⟩
    · rw [real_inner_comm]; exact h0
    · rw [real_inner_comm]; exact lt_of_le_of_ne (nonneg _ _) (Ne.symm hne)
    · intro l; rw [real_inner_comm]; exact nonneg _ _
  · intro i j
    have hit : ∀ e' ∈ T, p i ∈ supportTrace U (W e') := by
      fin_cases i
      · exact (Finset.mem_filter.mp hx).2
      · exact (Finset.mem_filter.mp hy).2
      · exact (Finset.mem_filter.mp hz).2
    have hj : e j ∈ T := by fin_cases j <;> assumption
    exact (Finset.mem_filter.mp (hit _ hj)).2

abbrev Pt3 := ℝ × ℝ × ℝ

def liftPoint (p : Pt3) : LiftSpace :=
  WithLp.toLp 2 ![p.1,p.2.1,p.2.2,p.1^2+p.2.1^2+p.2.2^2,1]

private def liftingPlane (x y z s : ℝ) : LiftSpace :=
  WithLp.toLp 2 ![-2*x,-2*y,-2*z,1,x^2+y^2+z^2-s]

def ballPower (B : ContinuousBall3 ℝ) (p : Pt3) : ℝ :=
  (p.1-B.cx)^2+(p.2.1-B.cy)^2+(p.2.2-B.cz)^2-B.rSq

private theorem lift_eval (p : Pt3) (x y z s : ℝ) :
    ⟪liftPoint p,liftingPlane x y z s⟫ = (p.1-x)^2+(p.2.1-y)^2+(p.2.2-z)^2-s := by
  simp [liftPoint,liftingPlane,EuclideanSpace.inner_toLp_toLp,dotProduct,Fin.sum_univ_succ]
  ring

/-- 在输入样本中，空球边界上的标号组成该球的迹。 -/
def emptyTrace {n : ℕ} (P : Fin n → Pt3) (B : ContinuousBall3 ℝ) : Finset (Fin n) :=
  univ.filter fun i => ballPower B (P i) = 0

/-- 空球的互不包含边界迹是 K₃,₃ 自由的。包含关系是对迹而非球心作比较。 -/
theorem maximal_empty_traces_k33 {n m : ℕ} (P : Fin n → Pt3) (hinj : Function.Injective P)
    (balls : Fin m → ContinuousBall3 ℝ)
    (empty : ∀ e i, 0 ≤ ballPower (balls e) (P i))
    (anti : ∀ e f, e ≠ f → ¬ emptyTrace P (balls e) ⊆ emptyTrace P (balls f)) :
    ∀ T ∈ (univ : Finset (Fin m)).powersetCard 3,
      (univ.filter (fun i => ∀ e ∈ T, i ∈ emptyTrace P (balls e))).card ≤ 2 := by
  classical
  let U (i : Fin n) := liftPoint (P i)
  let W (j : Fin m) := liftingPlane (balls j).cx (balls j).cy (balls j).cz (balls j).rSq
  have ev (i : Fin n) (j : Fin m) : ⟪U i,W j⟫ = ballPower (balls j) (P i) := lift_eval ..
  have eqt (j : Fin m) : supportTrace U (W j) = emptyTrace P (balls j) := by
    ext i; simp [supportTrace,emptyTrace,ev]
  have sep : ∀ i j : Fin n, i ≠ j → ∃ w : LiftSpace, ⟪U i,w⟫ = 0 ∧
      0 < ⟪U j,w⟫ ∧ ∀ k, 0 ≤ ⟪U k,w⟫ := by
    intro i j hij
    dsimp only [U]
    let A := P i
    refine ⟨liftingPlane A.1 A.2.1 A.2.2 0, ?_, ?_, ?_⟩
    · simp [A,lift_eval]
    · rw [lift_eval]
      have hn : P j ≠ A := fun h => hij (hinj h).symm
      by_contra! h
      have zeroes (a b c : ℝ) (h : a^2+b^2+c^2-0 ≤ 0) : a=0 ∧ b=0 ∧ c=0 := by
        have ha : a^2=0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
        have hb : b^2=0 := by nlinarith [sq_nonneg b,sq_nonneg c]
        have hc : c^2=0 := by nlinarith [sq_nonneg c]
        simpa using And.intro ha (And.intro hb hc)
      obtain ⟨eq1,eq2,eq3⟩ := zeroes _ _ _ h
      simp only [sub_eq_zero] at eq1 eq2 eq3
      exact hn (Prod.ext eq1 (Prod.ext eq2 eq3))
    · intro k; rw [lift_eval, sub_zero]; positivity
  simpa only [eqt] using support_traces_k33 U W sep
    (fun e i => (ev i e).symm ▸ empty e i)
    (fun e f h => by simpa only [eqt] using anti e f h)

/-- 真实三维空球的不可比较边界迹所定义的点集强网。 -/
theorem maximal_empty_balls_strong_net (n m : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (P : Fin n → Pt3) (hinj : Function.Injective P) (balls : Fin m → ContinuousBall3 ℝ)
    (empty : ∀ e i, 0 ≤ ballPower (balls e) (P i))
    (anti : ∀ e f, e ≠ f → ¬ emptyTrace P (balls e) ⊆ emptyTrace P (balls f))
    (heavy : ∀ e, ε*n ≤ ((emptyTrace P (balls e)).card:ℝ)) :
    (9 ≤ (n:ℝ)*ε^3 → (m:ℝ)*ε ≤ 3) ∧
    (∀ η : ℝ, 0 < η → 2*(2+η)^2 ≤ (n:ℝ)*ε^3*η*(1+η) → (m:ℝ)*ε ≤ 2+η) ∧
    ∃ N : Finset (Fin n), N.card ≤ m ∧ ∀ e, ∃ i ∈ N, ballPower (balls e) (P i) = 0 := by
  obtain ⟨h1,h2,N,hc,H⟩ := k33_finite_ranges n m hn ε hε (fun e => emptyTrace P (balls e)) heavy
    (maximal_empty_traces_k33 P hinj balls empty anti)
  exact ⟨h1,h2,N,hc,fun e => by obtain ⟨i,hi,h⟩ := H e; exact ⟨i,hi,(Finset.mem_filter.mp h).2⟩⟩
/-- 有限样本只诱导有限多个边界迹。每个重迹都包含一个极小重迹。 -/
theorem all_empty_ball_boundaries_strong_net {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (P : Fin n → Pt3) (hinj : Function.Injective P) :
    ∃ N : Finset (Fin n),
      (9 ≤ (n:ℝ)*ε^3 → (N.card:ℝ)*ε ≤ 3) ∧
      (∀ η : ℝ, 0 < η → 2*(2+η)^2 ≤ (n:ℝ)*ε^3*η*(1+η) → (N.card:ℝ)*ε ≤ 2+η) ∧
      ∀ B : ContinuousBall3 ℝ, (∀ i, 0 ≤ ballPower B (P i)) →
        ε*n ≤ ((emptyTrace P B).card:ℝ) → ∃ i ∈ N, ballPower B (P i) = 0 := by
  classical
  let H := (univ : Finset (Finset (Fin n))).filter fun t =>
    ∃ B : ContinuousBall3 ℝ, (∀ i, 0 ≤ ballPower B (P i)) ∧
      ε*n ≤ (t.card:ℝ) ∧ emptyTrace P B = t
  let M := H.filter fun t => ∀ u ∈ H, u ⊆ t → t ⊆ u
  have down (t : Finset (Fin n)) (ht : t ∈ H) : ∃ u ∈ M, u ⊆ t := by
    let L := H.filter fun u => u ⊆ t
    have hL : t ∈ L := mem_filter.mpr ⟨ht,Subset.rfl⟩
    obtain ⟨u,hu,hmin⟩ := exists_min_image L Finset.card ⟨t,hL⟩
    obtain ⟨huH,hut⟩ := mem_filter.mp hu
    refine ⟨u,mem_filter.mpr ⟨huH,?_⟩,hut⟩
    intro w hw hwu
    have hwL : w ∈ L := mem_filter.mpr ⟨hw,hwu.trans hut⟩
    exact (Finset.eq_of_subset_of_card_le hwu (hmin w hwL)).symm.subset
  let E : Fin M.card ≃ ↥M := (Fintype.equivFinOfCardEq (by simp)).symm
  have repB (e : Fin M.card) := (mem_filter.mp (show (E e).val ∈ H from (mem_filter.mp (E e).property).1)).2
  let balls (e : Fin M.card) : ContinuousBall3 ℝ := Classical.choose (repB e)
  have hrep (e : Fin M.card) := Classical.choose_spec (repB e)
  have eqt (e : Fin M.card) : emptyTrace P (balls e) = (E e).val := (hrep e).2.2
  obtain ⟨h3,h2,N,hN,hit⟩ := maximal_empty_balls_strong_net n M.card hn ε hε P hinj balls
    (fun e => (hrep e).1) (fun e f hne => by
      rw [eqt,eqt]
      intro hsub
      have hrev := (mem_filter.mp (E f).property).2 _ (mem_filter.mp (E e).property).1 hsub
      exact hne (E.injective (Subtype.ext (Finset.Subset.antisymm hsub hrev))))
    (fun e => by rw [eqt]; exact (hrep e).2.1)
  have hbound : (N.card:ℝ)*ε ≤ (M.card:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hε.le
  refine ⟨N,fun h => hbound.trans (h3 h),fun η h k => hbound.trans (h2 η h k),?_⟩
  intro B hem hheavy
  obtain ⟨u,hu,hus⟩ := down (emptyTrace P B) (mem_filter.mpr ⟨mem_univ _,B,hem,hheavy,rfl⟩)
  let e := E.symm ⟨u,hu⟩
  obtain ⟨i,hiN,h0⟩ := hit e
  have hi : i ∈ emptyTrace P (balls e) := mem_filter.mpr ⟨mem_univ _,h0⟩
  rw [eqt] at hi
  have hiu : i ∈ u := by simpa [e] using hi
  exact ⟨i,hiN,(mem_filter.mp (hus hiu)).2⟩

end
end EpsNets3D
