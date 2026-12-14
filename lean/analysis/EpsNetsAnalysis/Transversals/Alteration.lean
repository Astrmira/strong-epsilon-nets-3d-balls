module

public import EpsNetsAnalysis.TightBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace EpsNets3D.Transversals
noncomputable section
open scoped Classical
open Finset

variable {α ρ : Type}

/-- 独立保留每个点的概率。允许概率取两个端点。 -/
def prob (P : Finset α) (q : ℝ) (T : Finset α) := q^T.card * (1-q)^(P \ T).card

/-- 整条边被保留的概率。不要求不同边之间相互独立。 -/
theorem retained {P E : Finset α} (sub : E ⊆ P) (q : ℝ) :
    (∑ T ∈ P.powerset, prob P q T * (if E ⊆ T then (1:ℝ) else 0)) = q^E.card := by
  let g := fun x => if x ∈ E then (0:ℝ) else 1-q
  have h : (∏ x ∈ P, (q + g x)) = q^E.card := by
    rw [← prod_const]
    symm
    apply prod_subset_one_on_sdiff sub
    · intro x hx
      simp [g,(mem_sdiff.mp hx).2]
    · intro x hx
      simp [g,hx]
  rw [← h, prod_add]
  refine sum_congr rfl fun T ht => ?_
  by_cases e : E ⊆ T
  · rw [ite_eq_left e,mul_one,prod_const,prob]
    congr 1
    rw [← prod_const]
    refine prod_congr rfl fun x hx => ?_
    exact (ite_eq_right (fun h => (mem_sdiff.mp hx).2 (e h))).symm
  · obtain ⟨x,hx,xt⟩ := not_subset.mp e
    have z : ∏ y ∈ P \ T, g y = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨sub hx,xt⟩) (by simp [g,hx])
    rw [ite_eq_right e,z,mul_zero,mul_zero]

theorem prob_sum (P : Finset α) (q : ℝ) : ∑ T ∈ P.powerset, prob P q T = 1 := by
  simpa using retained (empty_subset P) q

theorem expected_count {ι : Type} (P : Finset α) (q : ℝ) (I : Finset ι)
    (E : ι → Finset α) (sub : ∀ i ∈ I, E i ⊆ P) :
    (∑ T ∈ P.powerset, prob P q T * ((I.filter (fun i => E i ⊆ T)).card : ℝ)) =
    ∑ i ∈ I, q^(E i).card := by
  have count (T : Finset α) :
      ((I.filter (fun i => E i ⊆ T)).card : ℝ) =
        ∑ i ∈ I, if E i ⊆ T then (1:ℝ) else 0 := by
    simp
  simp_rw [count,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => retained (sub i hi) q

theorem choose_retained (P : Finset α) (J : Finset (Finset α)) {r : ℕ}
    (hJ : ∀ E ∈ J, E ⊆ P ∧ E.card = r) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ T ⊆ P, (P.card : ℝ)*q - J.card*q^r ≤
      (T.card : ℝ) - (J.filter (· ⊆ T)).card := by
  let val := fun T : Finset α => (T.card : ℝ) - (J.filter (· ⊆ T)).card
  obtain ⟨T,ht,hmax⟩ := exists_max_image P.powerset val
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨T,mem_powerset.mp ht,?_⟩
  have a : (∑ S ∈ P.powerset, prob P q S * (S.card : ℝ)) = P.card * q := by
    have e := expected_count P q P (fun x => {x}) (fun _ hx => singleton_subset_iff.mpr hx)
    refine Eq.trans (b := ∑ S ∈ P.powerset, prob P q S *
      ((P.filter fun x => ({x} : Finset α) ⊆ S).card : ℝ)) ?_ (by simpa using e)
    refine sum_congr rfl fun S hs => ?_
    have eq : (P.filter fun x => ({x} : Finset α) ⊆ S) = S := by
      ext x
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun h => ⟨mem_powerset.mp hs h,h⟩⟩
    rw [eq]
  have b : (∑ S ∈ P.powerset, prob P q S * ((J.filter (· ⊆ S)).card : ℝ)) =
      J.card * q^r := by
    rw [expected_count P q J (fun E => E) (fun E h => (hJ E h).1)]
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun E h => by rw [(hJ E h).2]
  rw [← a,← b,← sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ P.powerset, prob P q S * val T := by
      refine sum_le_sum fun S hs => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hmax S hs)
        (mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hu) _))
    _ = _ := by rw [← sum_mul, prob_sum, one_mul]

/-- 用 J 中的 r 点子集命中所有重迹。子集可以是真迹，也可以只是重迹的子集。 -/
def Refines (R : ρ → α → Prop) (P : Finset α) (r : ℕ) (J : Finset (Finset α)) : Prop :=
  (∀ E ∈ J, E ⊆ P ∧ E.card = r) ∧
  ∀ A, r ≤ (P.filter (R A)).card → ∃ E ∈ J, ∀ x ∈ E, R A x

theorem alteration {R : ρ → α → Prop} {P : Finset α} {r : ℕ}
    {J : Finset (Finset α)} (hJ : Refines R P r J) (hr : 0 < r)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ U : Finset α, U ⊆ P ∧ (∀ A, r ≤ (P.filter (R A)).card → ∃ x ∈ U, R A x) ∧
      (U.card : ℝ) ≤ P.card * (1-q) + J.card * q^r := by
  obtain ⟨T,ts,ht⟩ := choose_retained P J hJ.1 hq hu
  have ne (E) (e : E ∈ J) : E.Nonempty := card_pos.mp (hr.trans_eq (hJ.1 E e).2.symm)
  let K := J.filter (· ⊆ T)
  let pick := fun E : Finset α => if h : E ∈ J then ({(ne E h).choose} : Finset α) else ∅
  let V := K.biUnion pick
  have fx (E) (e : E ∈ K) : pick E ⊆ E := by
    have f := (mem_filter.mp e).1
    simp only [pick,dite_eq_left f,singleton_subset_iff]
    exact (ne E f).choose_spec
  refine ⟨(P \ T) ∪ V,?_,?_,?_⟩
  · refine union_subset sdiff_subset ?_
    intro x hx
    obtain ⟨E,e,xe⟩ := mem_biUnion.mp hx
    exact (hJ.1 E (mem_filter.mp e).1).1 (fx E e xe)
  · intro A hA
    obtain ⟨E,e,each⟩ := hJ.2 A hA
    by_cases sub : E ⊆ T
    · let x := (ne E e).choose
      have mem : x ∈ pick E := by simp [pick,e,x]
      exact ⟨x,mem_union_right _ (mem_biUnion.mpr ⟨E,mem_filter.mpr ⟨e,sub⟩,mem⟩),
        each x (ne E e).choose_spec⟩
    · obtain ⟨x,xe,xt⟩ := not_subset.mp sub
      exact ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨(hJ.1 E e).1 xe,xt⟩),each _ xe⟩
  · have v : V.card ≤ K.card := by
      refine (card_biUnion_le).trans ?_
      have h : (∑ E ∈ K, (pick E).card) = ∑ _ ∈ K, 1 :=
        sum_congr rfl fun E e => by simp [pick,(mem_filter.mp e).1]
      simp [h]
    have h : ((P \ T) ∪ V).card + T.card ≤ P.card + K.card := by
      have a := card_union_le (P \ T) V
      have b := card_sdiff_add_card_eq_card ts
      omega
    have z : (((P \ T) ∪ V).card : ℝ) + T.card ≤ (P.card : ℝ) + (J.filter (· ⊆ T)).card := by
      exact_mod_cast h
    linarith

/-- 第九章的有限上界。若 J 至多为 N exp(L+t)，用同样的 t 支付删点误差。
这里没有把浅迹计数界作为公理。 -/
theorem critical_finite {R : ρ → α → Prop} {P : Finset α} {r : ℕ}
    {J : Finset (Finset α)} (hJ : Refines R P r J) (hr : 0 < r) (hp : P.Nonempty)
    {L t : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ t)
    (cnt : (J.card : ℝ) ≤ (P.card : ℝ) * Real.exp (L+t)) :
    ∃ U : Finset α, StrongNetAtLeast R ((r:ℝ)/P.card) P U ∧
      (U.card : ℝ) ≤ P.card * (1 - Real.exp (-(L+2*t)/r) + Real.exp (-t)) := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have pn : (P.card : ℝ) ≠ 0 := by exact_mod_cast hp.card_pos.ne'
  let q := Real.exp (-(L+2*t)/r)
  have qp : 0 ≤ q := (Real.exp_pos _).le
  have qu : q ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by linarith) rp.le)
  obtain ⟨U,sub,hit,sz⟩ := alteration hJ hr qp qu
  refine ⟨U,⟨sub,?_⟩,sz.trans ?_⟩
  · intro A ha
    rw [div_mul_cancel₀ _ pn] at ha
    exact hit A (by exact_mod_cast ha)
  · have qpow : q^r = Real.exp (-(L+2*t)) := by
      unfold q
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ rp.ne']
    have z := mul_le_mul_of_nonneg_right cnt (pow_nonneg qp r)
    rw [mul_assoc,qpow,← Real.exp_add, show L+t + -(L+2*t) = -t by ring] at z
    rw [mul_add (P.card:ℝ),qpow]
    exact add_le_add_right z _

/-- 与总稿 F 所用的最小网定义共用同一非严格阈值。 -/
def fixedSizes (R : ρ → α → Prop) (N r : ℕ) : Set ℕ :=
  {k | ∃ P : Finset α, P.card = N ∧ smallestStrongNet R ((r:ℝ)/N) P = k}

def H (R : ρ → α → Prop) (N r : ℕ) : ℕ := sSup (fixedSizes R N r)

theorem critical_upper (R : ρ → α → Prop) {N r : ℕ} (hn : 0 < N) (hr : 0 < r)
    (ex : ∃ P : Finset α, P.card = N) {L t : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ t)
    (count : ∀ P : Finset α, P.card = N → ∃ J, Refines R P r J ∧
      (J.card : ℝ) ≤ (N:ℝ) * Real.exp (L+t)) :
    (H R N r : ℝ) ≤ N * (1 - Real.exp (-(L+2*t)/r) + Real.exp (-t)) := by
  let B := (N:ℝ) * (1 - Real.exp (-(L+2*t)/r) + Real.exp (-t))
  have b0 : 0 ≤ B := by
    have h : Real.exp (-(L+2*t)/r) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le)
  apply le_trans _ (Nat.floor_le b0)
  apply Nat.cast_le.mpr
  apply csSup_le
  · obtain ⟨P,pc⟩ := ex
    exact ⟨_,P,pc,rfl⟩
  · rintro k ⟨P,pc,rfl⟩
    obtain ⟨J,hj,c⟩ := count P pc
    rw [← pc] at c
    obtain ⟨U,hU,b⟩ := critical_finite hj hr (card_pos.mp (pc.symm ▸ hn)) hl ht c
    rw [pc] at hU b
    have e : smallestStrongNet R ((r:ℝ)/N) P ≤ U.card := Nat.sInf_le
      (show U.card ∈ {k | ∃ V, StrongNetAtLeast R ((r:ℝ)/N) P V ∧ V.card = k} from ⟨U,hU,rfl⟩)
    exact e.trans (Nat.le_floor b)

open Filter Topology

/-- 临界区间的逐序列上界。应用时 L = b ln(N/r)，x = 1/c。
误差 t 随参数发散且相对 r 可忽略，允许随规模变化的计数余项。 -/
theorem critical_asymptotic (R : ρ → α → Prop) (N r : ℕ → ℕ) (L t : ℕ → ℝ)
    {x : ℝ} (main : Tendsto (fun n => L n / r n) atTop (𝓝 x))
    (err : Tendsto (fun n => t n / r n) atTop (𝓝 0))
    (grow : Tendsto t atTop atTop)
    (counts : ∀ᶠ n in atTop, 0 < N n ∧ 0 < r n ∧ 0 ≤ L n ∧
      (∃ P : Finset α, P.card = N n) ∧
      ∀ P : Finset α, P.card = N n → ∃ J, Refines R P (r n) J ∧
        (J.card : ℝ) ≤ (N n:ℝ) * Real.exp (L n+t n))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, (H R (N n) (r n) : ℝ) / N n < 1 - Real.exp (-x) + δ := by
  have slope : Tendsto (fun n => -(L n+2*t n)/(r n:ℝ)) atTop (𝓝 (-x)) := by
    simpa only [neg_div,add_div,mul_div_assoc,mul_zero, add_zero]
      using (main.add (err.const_mul 2)).neg
  have tail : Tendsto (fun n => Real.exp (-t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  have limit : Tendsto (fun n => 1 - Real.exp (-(L n+2*t n)/(r n:ℝ)) + Real.exp (-t n))
      atTop (𝓝 (1 - Real.exp (-x))) := by
    simpa only [Function.comp_apply,add_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub (Real.continuous_exp.continuousAt.tendsto.comp slope)).add tail
  filter_upwards [counts,grow.eventually (eventually_ge_atTop 0),
    limit.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))] with n hn ht h
  obtain ⟨np,rp,lp,ex,cnt⟩ := hn
  have p : (0:ℝ) < N n := by exact_mod_cast np
  exact lt_of_le_of_lt ((div_le_iff₀ p).mpr (by
    rw [mul_comm]
    exact critical_upper R np rp ex lp ht cnt)) h

end
end EpsNets3D.Transversals
