module

public import EpsNetsAnalysis.UniformSaddle
public import EpsNetsAnalysis.Scales
public import EpsNetsAnalysis.LocalSampling
public import EpsNetsAnalysis.DualEllipses
public import EpsNetsAnalysis.EmptyBalls
public import EpsNetsAnalysis.ExposedFaces
public import EpsNetsAnalysis.Polytope4DEuler
public import EpsNetsAnalysis.MomentCurveS3
public import EpsNetsAnalysis.DualBalls
public import EpsNetsAnalysis.TetrahedralAndTranslates
public import EpsNetsAnalysis.GeometricNets
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

open Real Set Filter Topology
open scoped Classical
namespace EpsNets3D
noncomputable section

/-- 论文的全尺度陈述。点集可依赖 ε，网点必须选自输入，重范围按严格阈值计数。 -/
theorem all_small_epsilon_finsets (a : ℝ) (ha : a < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < log (log (1/ε)) ∧
      (∃ P : Finset (ℝ × ℝ × ℝ), P.Nonempty ∧ ∀ N, StrongNet ContinuousBall3.contains ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) ∧
      (∃ P : Finset (ℝ × ℝ), P.Nonempty ∧ ∀ N, StrongNet ContinuousAxisEllipse2.contains ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) ∧
      (∃ P : Finset (ℝ × ℝ), P.Nonempty ∧ ∀ N, StrongNet AxisBox.contains ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (40/(1-a))
  let p := m+16
  have hp : 16 ≤ p := by dsimp [p]; omega
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have ham : a ≤ (p:ℝ)/((p:ℝ)+40) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hm
    dsimp [p]; push_cast; nlinarith
  obtain ⟨X,hX,hall⟩ := uniform_reciprocal_hard p hp
  let C := X + exp 1
  have hC : 0 < C := by dsimp [C]; linarith [Real.exp_pos 1]
  refine ⟨1/C,by positivity,?_⟩
  intro ε hε hsmall
  have hCx : C < 1/ε := by
    apply (lt_div_iff₀ hε).mpr
    have h := (lt_div_iff₀ hC).mp hsmall
    linarith only [h, mul_comm C ε]
  have hex : exp 1 < 1/ε := by dsimp [C] at hCx; linarith
  have hlog : 0 < log (log (1/ε)) := Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).mpr hex)
  obtain ⟨n,r,s,hn,_,hheavy,hard,hbound⟩ := hall (1/ε) (by dsimp [C] at hCx; linarith [Real.exp_pos 1])
  have hheavy' : ε*n < (r:ℝ) := by
    field_simp [hε.ne'] at hheavy
    nlinarith only [hheavy]
  obtain ⟨⟨P₁,h₁,k₁⟩,⟨P₂,h₂,k₂⟩,⟨P₃,h₃,k₃⟩⟩ := hard_sample_to_finsets ε n r s hheavy' hard
  have hs : a*log (log (1/ε)) ≤ ε*s := by
    apply le_trans (mul_le_mul_of_nonneg_right ham hlog.le)
    simpa [div_div_eq_mul_div, mul_comm] using hbound
  refine ⟨hlog,⟨P₃, Finset.card_pos.mp (h₃ ▸ hn), ?_⟩,⟨P₂, Finset.card_pos.mp (h₂ ▸ hn), ?_⟩,⟨P₁, Finset.card_pos.mp (h₁ ▸ hn), ?_⟩⟩
  · intro N hN; exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (k₃ N hN).le) hε.le)
  · intro N hN; exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (k₂ N hN).le) hε.le)
  · intro N hN; exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (k₁ N hN).le) hε.le)

/-- 最坏点集上最小强网的归一化代价。扩展实数保证上确界总有定义。 -/
def worstNormalizedNet {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) : EReal :=
  ⨆ P : Finset α, ⨅ N : {A : Finset α // StrongNet ranges ε P A},
    ((ε*(N.val.card : ℝ)/log (log (1/ε)) : ℝ) : EReal)

/-- 通常阈值的极值只取非空点集，避免空样本使所有范围都满足闭阈值。 -/
def worstNormalizedNetAtLeast {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) : EReal :=
  ⨆ P : {S : Finset α // S.Nonempty}, ⨅ N : {A : Finset α // StrongNetAtLeast ranges ε P.val A},
    ((ε*(N.val.card:ℝ)/log (log (1/ε)) : ℝ) : EReal)

theorem self_strong_net_at_least {α ρ : Type} (ranges : ρ → α → Prop)
    {ε : ℝ} (he : 0 < ε) {P : Finset α} (hne : P.Nonempty) : StrongNetAtLeast ranges ε P P := by
  classical
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro A hA
  have h : 0 < (P.filter (ranges A)).card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos he (by exact_mod_cast Finset.card_pos.mpr hne)) hA
  obtain ⟨z,hz⟩ := Finset.card_pos.mp h
  exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

private theorem unit_liminf_of_all_scales (G : ℝ → EReal)
    (h : ∀ a : ℝ, a < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → (a:EReal) ≤ G ε) :
    (1:EReal) ≤ Filter.liminf G (𝓝[>] (0:ℝ)) := by
  by_contra! hbad
  obtain ⟨a,ha,ha1⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
  obtain ⟨δ,hδ,hh⟩ := h a (by exact_mod_cast ha1)
  apply (not_lt_of_ge ?_) ha
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact hh ε hε.1 hε.2

private theorem liminf_of_witnesses {α ρ : Type} (ranges : ρ → α → Prop)
    (h : ∀ a : ℝ, a < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < log (log (1/ε)) ∧ ∃ P : Finset α, P.Nonempty ∧ ∀ N, StrongNet ranges ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) :
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNet ranges) (𝓝[>] (0:ℝ)) := by
  apply unit_liminf_of_all_scales
  intro a ha
  obtain ⟨δ,hδ,hh⟩ := h a ha
  refine ⟨δ,hδ,?_⟩
  intro ε hpos hlt
  obtain ⟨hl,P,_,hP⟩ := hh ε hpos hlt
  unfold worstNormalizedNet
  apply le_iSup_of_le P
  apply le_iInf
  intro N
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hl).mpr (hP N.val N.property))

private theorem liminf_at_least_of_witnesses {α ρ : Type} (ranges : ρ → α → Prop)
    (h : ∀ a : ℝ, a < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < log (log (1/ε)) ∧ ∃ P : Finset α, P.Nonempty ∧ ∀ N, StrongNet ranges ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) :
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNetAtLeast ranges) (𝓝[>] (0:ℝ)) := by
  apply unit_liminf_of_all_scales
  intro a ha
  obtain ⟨δ,hδ,hh⟩ := h a ha
  refine ⟨δ,hδ,?_⟩
  intro ε hpos hlt
  obtain ⟨hl,P,hne,hP⟩ := hh ε hpos hlt
  unfold worstNormalizedNetAtLeast
  apply le_iSup_of_le ⟨P,hne⟩
  apply le_iInf
  intro N
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hl).mpr (hP N.val N.property.toStrict))

/-- 三维欧氏开球及二维轴平行开椭圆的自然对数单位系数下界。 -/
theorem real_balls_and_ellipses_liminf :
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNet (ContinuousBall3.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) ∧
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNet (ContinuousAxisEllipse2.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) := by
  constructor <;> apply liminf_of_witnesses <;> intro a ha
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.1⟩⟩
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.1⟩⟩
/-- 同一有限前缀构造给出矩形族的全尺度推论。 -/
theorem real_rectangles_liminf :
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNet (AxisBox.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) := by
  apply liminf_of_witnesses
  intro a ha
  obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
  exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.2⟩⟩

/-- 三个范围族按通常的非严格重范围约定，也同时具有单位系数下界。 -/
theorem real_standard_threshold_liminf :
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNetAtLeast (ContinuousBall3.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) ∧
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNetAtLeast (ContinuousAxisEllipse2.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) ∧
    (1 : EReal) ≤ Filter.liminf (worstNormalizedNetAtLeast (AxisBox.contains (F:=ℝ))) (𝓝[>] (0:ℝ)) := by
  refine ⟨?_,?_,?_⟩ <;> apply liminf_at_least_of_witnesses <;> intro a ha
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.1⟩⟩
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.1⟩⟩
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.2⟩⟩
/-- 常用非严格阈值下，一份输入上最小强网的实际整数大小。 -/
def smallestStrongNet {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) (P : Finset α) : ℕ :=
  sInf {k : ℕ | ∃ N : Finset α, StrongNetAtLeast ranges ε P N ∧ N.card = k}

/-- 论文的 F(ε)，先在每个非空有限点集上取最小网，再对点集取上确界。 -/
def extremalStrongNetSize {α ρ : Type} (ranges : ρ → α → Prop) (ε : ℝ) : EReal :=
  ⨆ P : {S : Finset α // S.Nonempty}, ((smallestStrongNet ranges ε P.val : ℝ) : EReal)

private theorem extremal_liminf_from_witnesses {α ρ : Type} (ranges : ρ → α → Prop)
    (h : ∀ a : ℝ, a < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < log (log (1/ε)) ∧ ∃ P : Finset α, P.Nonempty ∧ ∀ N, StrongNet ranges ε P N →
        a * log (log (1/ε)) ≤ ε*N.card) :
    (1:EReal) ≤ Filter.liminf (fun ε : ℝ => ((ε/log (log (1/ε)):ℝ):EReal)*extremalStrongNetSize ranges ε) (𝓝[>] 0) := by
  apply unit_liminf_of_all_scales
  intro a ha
  obtain ⟨δ,hδ,H⟩ := h a ha
  refine ⟨δ,hδ,?_⟩
  intro ε he hδ'
  obtain ⟨hl,P,hne,hard⟩ := H ε he hδ'
  let sizes := {k : ℕ | ∃ N : Finset α, StrongNetAtLeast ranges ε P N ∧ N.card = k}
  have hsize : sizes.Nonempty := ⟨P.card,P,self_strong_net_at_least ranges he hne,rfl⟩
  obtain ⟨N,hN,hcard⟩ := Nat.sInf_mem hsize
  have hk : N.card = smallestStrongNet ranges ε P := hcard
  have hfin : a ≤ ε/log (log (1/ε))*(N.card:ℝ) := by
    rw [div_mul_eq_mul_div]; exact (le_div_iff₀ hl).mpr (hard N hN.toStrict)
  calc
    (a:EReal) ≤ ((ε/log (log (1/ε))*(N.card:ℝ):ℝ):EReal) := EReal.coe_le_coe_iff.mpr hfin
    _ = ((ε/log (log (1/ε)):ℝ):EReal)*((smallestStrongNet ranges ε P:ℝ):EReal) := by rw [hk,EReal.coe_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_iSup_of_le ⟨P,hne⟩ le_rfl)
      (EReal.coe_nonneg.mpr (div_nonneg he.le hl.le))

/-- 论文定理 32.2b 的原式：归一化系数乘在未归一化极值 F(ε) 的外面。 -/
theorem manuscript_theorem_32_2b :
    let L {α ρ : Type} (ranges : ρ → α → Prop) :=
      Filter.liminf (fun ε : ℝ => ((ε/log (log (1/ε)):ℝ):EReal)*extremalStrongNetSize ranges ε) (𝓝[>] 0)
    (1:EReal) ≤ L (AxisBox.contains (F:=ℝ)) ∧
    (1:EReal) ≤ L (ContinuousAxisEllipse2.contains (F:=ℝ)) ∧
    (1:EReal) ≤ L (ContinuousBall3.contains (F:=ℝ)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> apply extremal_liminf_from_witnesses <;> intro a ha
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.2⟩⟩
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.2.1⟩⟩
  · obtain ⟨δ,hδ,H⟩ := all_small_epsilon_finsets a ha
    exact ⟨δ,hδ,fun ε h₁ h₂ => ⟨(H ε h₁ h₂).1,(H ε h₁ h₂).2.1⟩⟩

end
end EpsNets3D
