module

public import EpsNetsAnalysis.Transversals.Profile.Threshold

@[expose] public section

namespace EpsNets3D.StrongProfile
noncomputable section
open scoped Classical
open Filter Real Transversals Transversals.Profile

/- 把四维提升定理接到本文原有的开球、开椭圆谓词。
   上界允许开闭混合，下界只用含原点的开单位球。 -/
def triple (p : Pt 3) : ℝ × ℝ × ℝ := (p 0, p 1, p 2)

theorem triple_injective : Function.Injective triple := by
  intro p q eq
  simp only [triple, Prod.mk.injEq] at eq
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2

abbrev UnitQuery := {q : Ball 3 // q.rad2 = 1 ∧ contains q 0 ∧ q.closed = false}

def toBall (q : UnitQuery) : ContinuousBall3 ℝ :=
  ⟨q.val.c 0, q.val.c 1, q.val.c 2, q.val.rad2, q.val.pos⟩

theorem open_iff (q : UnitQuery) (p : Pt 3) :
    openUnit q p ↔ (toBall q).contains (triple p) := by
  simp [openUnit, contains, q.property.2.2, sqDist, Fin.sum_univ_succ,
    toBall, triple, ContinuousBall3.contains, pow_two, add_assoc]

theorem open_ball_family : Family (ContinuousBall3.contains (F := ℝ)) 4 := by
  refine ⟨by decide, Shallow.balls, ?_⟩
  exact Switch.Wire.Implements.map (open_family (d := 4) (by decide)).tables
    triple triple_injective toBall open_iff

variable {α ρ : Type}

/-- 固定点数时的极值模型，使用自然对数。 -/
def target (N r : ℕ) : ℝ := N * (1 - exp (-(log ((N : ℝ) / r) / r)))

/-- 先固定精度，再统一处理所有足够大的倒数阈值和整数门槛。 -/
def Sharp (Q : ρ → α → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 8 ≤ T ∧
    (∀ t : ℝ, T ≤ t →
      (↑((1-δ)*(t * log t)) : EReal) ≤ extremalStrongNetSize Q (1/t) ∧
      extremalStrongNetSize Q (1/t) ≤ (↑((1+δ)*(t * log t)) : EReal)) ∧
    (∀ N r : ℕ, 0 < N → 0 < r → T ≤ (N : ℝ) / r →
      (1-δ) * target N r ≤ (H Q N r : ℝ) ∧ (H Q N r : ℝ) ≤ (1+δ) * target N r)

/-- 每个点数先选一份样本，再同时检验紧区间内的所有门槛。 -/
def Window (Q : ρ → α → Prop) : Prop :=
  ∀ δ c C : ℝ, 0 < δ → 0 < c → c ≤ C → ∃ T : ℝ, 8 ≤ T ∧
    ∀ N : ℕ, 0 < N → ∃ X : Finset α, X.card = N ∧
      ∀ r : ℕ, 0 < r → T ≤ (N : ℝ) / r →
        c * log ((N : ℝ) / r) ≤ r → (r : ℝ) ≤ C * log ((N : ℝ) / r) →
        (1-δ) * target N r ≤ (smallestStrongNet Q ((r : ℝ)/N) X : ℝ) ∧
        (smallestStrongNet Q ((r : ℝ)/N) X : ℝ) ≤ (1+δ) * target N r

theorem coefficient_one {Q : ρ → α → Prop} (h : Family Q 4) : Sharp Q ∧ Window Q := by
  have one : b 4 = 1 := by norm_num [b]
  constructor
  · intro δ d
    obtain ⟨T, t, l, p⟩ := threshold_profile d
    refine ⟨T, t, ?_, ?_⟩
    · intro x a
      simpa only [lead, one, one_mul] using l x a h
    · intro N r n k a
      simpa only [target, frac, gain, one, one_mul] using p h n k a
  · intro δ c C d a e
    obtain ⟨T, t, w⟩ := common_sample d a (a.trans_le e)
    refine ⟨T, t, ?_⟩
    intro N n
    simpa only [target, frac, gain, one, one_mul] using w h n

/-- 与二进构造使用完全相同的开球和开椭圆定义。 -/
theorem balls : Sharp (ContinuousBall3.contains (F := ℝ)) ∧
    Window (ContinuousBall3.contains (F := ℝ)) :=
  coefficient_one open_ball_family

theorem ellipses : Sharp (ContinuousAxisEllipse2.contains (F := ℝ)) ∧
    Window (ContinuousAxisEllipse2.contains (F := ℝ)) :=
  coefficient_one ellipse_family

theorem unit_balls : Sharp (openUnit (d := 3)) ∧ Window (openUnit (d := 3)) :=
  coefficient_one (open_family (d := 4) (by decide))

theorem tangent_ellipses : Sharp Switch.Wire.quadrant ∧ Window Switch.Wire.quadrant :=
  coefficient_one quadrant_family

/-- 先用双边估计排除无穷值，再取实数比值的极限。 -/
theorem leading_limit {Q : ρ → α → Prop} (law : Sharp Q) :
    Tendsto (fun t : ℝ => (extremalStrongNetSize Q (1/t)).toReal / (t * log t))
      atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨T, t0, p, _⟩ := law (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨l,u⟩ := p t ht
  have base : 0 < t * log t := mul_pos (by linarith) (log_pos (by linarith))
  have lo := EReal.toReal_le_toReal l (EReal.coe_ne_bot _)
    (ne_of_lt (u.trans_lt (EReal.coe_lt_top _)))
  have hi := EReal.toReal_le_toReal u
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le l)) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at lo hi
  have a := (le_div_iff₀ base).mpr lo
  have b := (div_le_iff₀ base).mpr hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- 把倒数阈值稍微减小，在精度余量内得到严格重范围的有限见证。 -/
theorem strict_lower {Q : ρ → α → Prop} (law : Sharp Q) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ X : Finset α, X.Nonempty ∧
      ∀ S, StrongNet Q (1/t) X S → (1-δ) * (t * log t) < (S.card : ℝ) := by
  obtain ⟨T, t0, p, _⟩ := law (δ/2) (by positivity)
  filter_upwards [eventually_gt_atTop T] with t ht
  have tp : 0 < t := by linarith
  let L := (1-δ) * (t * log t)
  let f := fun x : ℝ => (1-δ/2) * (x * log x)
  have margin : L < f t :=
    mul_lt_mul_of_pos_right (by linarith) (mul_pos tp (log_pos (by linarith)))
  have cont : ContinuousAt f t :=
    continuousAt_const.mul (continuousAt_id.mul (continuousAt_log tp.ne'))
  have near : {x | L < f x} ∈ nhds t := cont (Ioi_mem_nhds margin)
  obtain ⟨a,b,⟨at',tb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨u,hu,ut⟩ := exists_between (max_lt ht at')
  obtain ⟨tu,au⟩ := max_lt_iff.mp hu
  have up : 0 < u := by linarith
  have lu : L < f u := sub ⟨au,ut.trans tb⟩
  have lt : (L : EReal) < extremalStrongNetSize Q (1/u) :=
    (EReal.coe_lt_coe_iff.mpr lu).trans_le (p u tu.le).1
  unfold extremalStrongNetSize at lt
  obtain ⟨X,hX⟩ := lt_iSup_iff.mp lt
  refine ⟨X.val,X.property,?_⟩
  intro S s
  have net : StrongNetAtLeast Q (1/u) X.val S := by
    refine ⟨s.1, fun A h => s.2 A ?_⟩
    have count : (0:ℝ) < X.val.card := by exact_mod_cast Finset.card_pos.mpr X.property
    exact (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt up ut) count).trans_le h
  have sm : smallestStrongNet Q (1/u) X.val ≤ S.card :=
    Nat.sInf_le (s := {k : ℕ | ∃ Y, StrongNetAtLeast Q (1/u) X.val Y ∧ Y.card = k})
      ⟨S,net,rfl⟩
  exact (EReal.coe_lt_coe_iff.mp hX).trans_le (Nat.cast_le.mpr sm)

/-- 临界曲线。沿任意满足比例条件的序列，最坏情形下选入点的比例趋于指定常数。 -/
theorem critical_limit {Q : ρ → α → Prop} (law : Sharp Q)
    {N r : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (nn : ∀ᶠ i in atTop, 0 < N i) (rr : ∀ᶠ i in atTop, 0 < r i)
    (large : Tendsto (fun i => (N i : ℝ) / r i) atTop atTop)
    (ratio : Tendsto (fun i => (r i : ℝ) / log ((N i : ℝ) / r i)) atTop (nhds c)) :
    Tendsto (fun i => (H Q (N i) (r i) : ℝ) / N i) atTop (nhds (1 - exp (-(1/c)))) := by
  let f (i : ℕ) := 1 - exp (-(log ((N i : ℝ) / r i) / r i))
  have lim : Tendsto f atTop (nhds (1 - exp (-(1/c)))) := by
    simpa only [f, inv_div, one_div] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ratio.inv₀ hc.ne').neg.rexp)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he2 := half_pos he
  obtain ⟨T, _, _, p⟩ := law (ε/2) he2
  filter_upwards [nn, rr, large.eventually (eventually_ge_atTop T),
    Metric.tendsto_nhds.mp lim (ε/2) he2] with i n k t a
  have np : 0 < (N i : ℝ) := by exact_mod_cast n
  obtain ⟨l,u⟩ := p (N i) (r i) n k t
  have lo : (1-ε/2)*f i ≤ (H Q (N i) (r i) : ℝ)/N i := by
    apply (le_div_iff₀ np).mpr
    simpa only [target, f, mul_assoc, mul_comm, mul_left_comm] using l
  have hi : (H Q (N i) (r i) : ℝ)/N i ≤ (1+ε/2)*f i := by
    apply (div_le_iff₀ np).mpr
    simpa only [target, f, mul_assoc, mul_comm, mul_left_comm] using u
  have small : ε/2 * f i ≤ ε/2 := mul_le_of_le_one_right he2.le
    (sub_le_self _ (exp_pos _).le)
  apply lt_of_le_of_lt (dist_triangle _ (f i) _)
  have close : dist ((H Q (N i) (r i) : ℝ)/N i) (f i) ≤ ε/2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  exact (add_lt_add_of_le_of_lt close a).trans_eq (add_halves ε)

end
end EpsNets3D.StrongProfile
