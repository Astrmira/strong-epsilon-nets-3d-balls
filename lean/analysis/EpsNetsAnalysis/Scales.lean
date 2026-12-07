module

public import EpsNets3D.ProbabilisticLimInf
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Real
namespace EpsNets3D
noncomputable section

/-- 调和数与自然对数之间的比较，使用同一套实数类型类实例。 -/
private theorem log_succ_le_harm (t : ℕ) : log ((t:ℝ)+1) ≤ harmonicF (F := ℝ) t := by
  induction t with
  | zero => simp [harmonicF]
  | succ t ih =>
    have hp : 0 < (t:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < ((t:ℝ)+2)/((t:ℝ)+1) by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at h
    have he : ((t:ℝ)+2)/((t:ℝ)+1)-1 = 1/((t:ℝ)+1) := by field_simp; ring
    rw [he] at h
    rw [harmonicF]
    change log ((↑(t+1):ℝ)+1) ≤ harmonicF t + 1/(((t:Int)+1:Int):ℝ)
    push_cast
    rw [show (t:ℝ)+1+1 = t+2 by ring]
    linarith

private theorem depth_pos (p d : ℕ) (hp : 16 ≤ p) : 1 ≤ scaleDepth p d := by
  have h := bSeq_ge_p_sq p (scaleJ p d + scaleD p d)
  change 1 ≤ bSeq p _; nlinarith

private theorem base_ge_arg (p d : ℕ) (hp : 16 ≤ p) : d+1 ≤ scaleBase p d := by
  have grow (i : ℕ) : i+1 ≤ bSeq p i := by
    induction i with
    | zero => simp [bSeq]; nlinarith
    | succ i ih =>
      have h := bSeq_ge_p_sq p i
      have hpos : 0 < p := by omega
      have hu : 1 ≤ (bSeq p i + p - 1)/p := (Nat.le_div_iff_mul_le hpos).2 (by nlinarith [Nat.sub_add_cancel (show 1 ≤ bSeq p i + p by nlinarith)])
      simp only [bSeq]; omega
  have hT : d+1 ≤ scaleDepth p d := by
    apply le_trans _ (grow _)
    simp only [scaleJ, scaleD, scaleArg]
    have h : 1 ≤ p*p*p := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have ht : 1 ≤ d + 6*(p+2) := by omega
    have h1 := Nat.mul_le_mul_right (d+6*(p+2)) h
    have h2 := Nat.mul_le_mul_left (p*p*p*(d+6*(p+2))) ht
    omega
  apply le_trans hT
  dsimp [scaleBase,scaleBlock]
  exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_mul_of_pos_right _ (by positivity))

/-- 在当前尺度与下一个尺度之间，对双对数给出一致的上界。 -/
private def coeff (p : ℕ) : ℝ := ((p:ℝ)+1)/(p:ℝ)^2
private def logConst (p : ℕ) : ℝ :=
  log ((2*(p:ℝ))*(((p:ℝ)+2)*((p:ℝ)+1)^2) + 1 + 2*((p:ℝ)*((p:ℝ)+1))) + harmonicF (F:=ℝ) (p*p)

private theorem loglog_upper (p d : ℕ) (hp : 16 ≤ p) (x : ℝ) (hx : 1 < x)
    (hx' : x ≤ 2*(p:ℝ)*scaleBase p d) :
    log (log x) ≤ logConst p + coeff p * (scaleJ p d + scaleD p d : ℕ) := by
  let T := scaleDepth p d
  let q : ℝ := (p:ℝ)*((p:ℝ)+1)
  let C : ℝ := ((p:ℝ)+2)*((p:ℝ)+1)^2
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ht : (1:ℝ) ≤ T := by exact_mod_cast depth_pos p d hp
  have ht0 : (0:ℝ) < T := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let A : ℝ := 2*p*C + 1 + 2*q
  have hA : 0 < A := by dsimp [A]; positivity
  have he : 2*(p:ℝ)*scaleBase p d = (2*p*C)*(T:ℝ)*q^(2*T) := by
    simp only [scaleBase,scaleBlock, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, q, C, T]
    ring
  rw [he] at hx'
  have hlog := Real.log_le_log (by linarith : 0 < x) hx'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 2*(p:ℝ)*C by positivity)
  have h2 := Real.log_le_sub_one_of_pos ht0
  have h3 := Real.log_le_sub_one_of_pos hq
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2*T by positivity)
  have h5 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(p:ℝ)*C by positivity)
  push_cast at hlog
  have hAlog : log x ≤ A*T := by dsimp [A]; nlinarith
  have hlast := Real.log_le_log (Real.log_pos hx) hAlog
  rw [Real.log_mul hA.ne' ht0.ne'] at hlast
  have hH := (bSeq_growth_and_harmonicF (F := ℝ) p (by omega) (scaleJ p d + scaleD p d)).2
  change harmonicF (F:=ℝ) T - harmonicF (p*p) ≤ ((↑(p+1):ℝ)/(↑(p*p):ℝ)) * (↑(scaleJ p d + scaleD p d):ℝ) at hH
  have hlt := Real.log_le_log ht0 (show (T:ℝ) ≤ T+1 by linarith)
  have hH2 := log_succ_le_harm T
  unfold logConst coeff
  change log (log x) ≤ log A + harmonicF (F:=ℝ) (p*p) + _ 
  push_cast at hH ⊢
  rw [pow_two]; linarith

private theorem next_index (p d : ℕ) (hp : 16 ≤ p) :
    p*(scaleJ p (d+1)+scaleD p (d+1)) ≤ (p+2)*scaleJ p d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold scaleJ scaleD scaleArg
  ring_nf
  omega

private theorem arg_le_J (p d : ℕ) (hp : 16 ≤ p) : d ≤ scaleJ p d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold scaleJ scaleArg
  ring_nf
  omega

/-- 给定连续倒尺度 x，在相邻构造层之间选择一个整数倍。 -/
private theorem select_layer (p d₀ : ℕ) (hp : 16 ≤ p) (x : ℝ)
    (hx : 2*(p:ℝ)*scaleBase p d₀ ≤ x) :
    ∃ d ≥ d₀, 2*(p:ℝ)*scaleBase p d ≤ x ∧ x < 2*(p:ℝ)*scaleBase p (d+1) := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp
  have hex : ∃ k : ℕ, x < 2*(p:ℝ)*scaleBase p (d₀+k) := by
    refine ⟨m, lt_of_lt_of_le hm ?_⟩
    have hh : (m:ℝ) ≤ scaleBase p (d₀+m) := by exact_mod_cast (le_trans (by omega : m ≤ d₀+m+1) (base_ge_arg p (d₀+m) hp))
    nlinarith [mul_nonneg (show 0 ≤ 2*(p:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) (scaleBase p (d₀+m)))]
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by intro h; rw [h,Nat.add_zero] at hspec; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlo := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hspec
  exact ⟨d₀+j,by omega,le_of_not_gt hlo, by simpa [Nat.add_assoc] using hspec⟩

private theorem scaled_lower (p d : ℕ) (hp : 16 ≤ p) :
    (scaleBase p d : ℝ)*(scaleJ p d : ℝ) ≤ ((p:ℝ)+5)*scaleBudget p d := by
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp
  have hc : ((p:ℝ)+2)*((p:ℝ)+1)^2 ≤ ((p:ℝ)+5)*(p:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-16 by linarith) (show 0 ≤ (p:ℝ)+11 by linarith)]
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ (scaleBlock p d : ℝ)*(scaleJ p d : ℝ) by positivity)
  simp only [scaleBase,scaleBudget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [h]

/-- 对每个充分大的实倒尺度 x，都有阈值严格重于 n/x 的同一点集难例。 -/
theorem uniform_reciprocal_hard (p : ℕ) (hp : 16 ≤ p) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
      ∃ n r s : ℕ, 0 < n ∧ 0 < r ∧ (n:ℝ) < x*r ∧ HardSample ℝ n r s ∧
        ((p:ℝ)/((p:ℝ)+40))*log (log x) ≤ (s:ℝ)/x := by
  classical
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp
  have hpp : (0:ℝ) < p := by linarith
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (((p:ℝ)^2)*logConst p)
  let X := 2*(p:ℝ)*scaleBase p d₀
  have hX : 1 < X := by
    have hb : (1:ℝ) ≤ scaleBase p d₀ := by exact_mod_cast (le_trans (by omega : 1 ≤ d₀+1) (base_ge_arg p d₀ hp))
    dsimp [X]; nlinarith [mul_nonneg hpp.le (sub_nonneg.mpr hb)]
  refine ⟨X,hX,?_⟩
  intro x hx
  obtain ⟨d, hd, hlo, hhi⟩ := select_layer p d₀ hp x hx
  let B : ℝ := scaleBase p d
  let J : ℝ := scaleJ p d
  have hB : (0:ℝ) < B := by dsimp [B]; exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d+1) (base_ge_arg p d hp))
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hx1 : 1 < x := lt_of_lt_of_le hX hx
  have hx0 : 0 < x := by linarith
  have habs : (p:ℝ)^2*logConst p ≤ J := by
    exact hd₀.le.trans (by dsimp [J]; exact_mod_cast (hd.trans (arg_le_J p d hp)))
  have hi : (p:ℝ)*((scaleJ p (d+1) + scaleD p (d+1) : ℕ):ℝ) ≤ ((p:ℝ)+2)*J := by dsimp [J]; exact_mod_cast next_index p d hp
  have hlog := loglog_upper p (d+1) hp x hx1 hhi.le
  have hlog' : (p:ℝ)^2*log (log x) ≤ ((p:ℝ)+5)*J := by
    unfold coeff at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg (p:ℝ))
    field_simp [hpp.ne'] at hmul
    have hi' : ((p:ℝ)+1)*((scaleJ p (d+1)+scaleD p (d+1):ℕ):ℝ) ≤ ((p:ℝ)+4)*J := by
      have h2 : ((scaleJ p (d+1)+scaleD p (d+1):ℕ):ℝ) ≤ 2*J := by
        by_contra! hh
        nlinarith [mul_lt_mul_of_pos_left hh hpp, mul_nonneg hJ (show 0 ≤ (p:ℝ)-2 by linarith)]
      linarith
    nlinarith only [hmul, habs, hi']
  -- 将倒尺度向下取整并减一，故对论文的严格重球约定也成立。
  let b := ⌊x/B⌋₊ - 1
  have hy : 2*(p:ℝ) ≤ x/B := (le_div_iff₀ hB).mpr hlo
  have hfl := Nat.floor_le (show 0 ≤ x/B by positivity)
  have hfr := Nat.lt_floor_add_one (x/B)
  have hfl2 : 2 ≤ ⌊x/B⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hb : 0 < b := by dsimp [b]; omega
  have hbF : (b:ℝ) = (⌊x/B⌋₊:ℝ)-1 := by dsimp [b]; rw [Nat.cast_sub (by omega)]; norm_num
  have hbLt : (b:ℝ)*B < x := (lt_div_iff₀ hB).mp (by linarith)
  have hbLo : (1-1/(p:ℝ))*x ≤ (b:ℝ)*B := by
    have hyy : x/B - 2 ≤ (b:ℝ) := by linarith
    have hclose : (1-1/(p:ℝ))*(x/B) ≤ (b:ℝ) := by
      have hxyp : 2 ≤ (x/B)/(p:ℝ) := (le_div_iff₀ hpp).mpr hy
      calc (1-1/(p:ℝ))*(x/B) = x/B - (x/B)/(p:ℝ) := by ring
           _ ≤ x/B-2 := by linarith only [hxyp]
           _ ≤ _ := hyy
    apply (div_le_iff₀ hB).mp
    simpa [mul_div_assoc] using hclose
  obtain ⟨r,hr,hcert⟩ := (double_log_with_multiplesF (F:=ℝ) p d hp).1 b hb
  refine ⟨scaleBase p d*b*r,r,scaleBudget p d*b, Nat.mul_pos (Nat.mul_pos (by dsimp [B] at hB; exact_mod_cast hB) hb) hr,hr,?_,hcert,?_⟩
  · push_cast; exact mul_lt_mul_of_pos_right (by simpa [B,mul_comm] using hbLt) (by exact_mod_cast hr)
  · have hsl := scaled_lower p d hp
    change B*J ≤ ((p:ℝ)+5)*(scaleBudget p d:ℝ) at hsl
    have hh1 := mul_le_mul_of_nonneg_right hbLo hJ
    have hh2 := mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg (α:=ℝ) b)
    have hLow : ((p:ℝ)-1)*J ≤ (p:ℝ)*((p:ℝ)+5)*((scaleBudget p d:ℝ)*b/x) := by
      have ht : ((1-1/(p:ℝ))*x)*J ≤ ((p:ℝ)+5)*((scaleBudget p d:ℝ)*b) := by
        calc
          _ ≤ ((b:ℝ)*B)*J := hh1
          _ = (b:ℝ)*(B*J) := by ring
          _ ≤ _ := by nlinarith only [hh2]
      field_simp [ne_of_gt hpp] at ht
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hx0).mpr
      nlinarith only [ht]
    have hfac : ((p:ℝ)+5)^2 ≤ ((p:ℝ)-1)*((p:ℝ)+40) := by nlinarith
    push_cast
    have hPos : 0 ≤ (scaleBudget p d:ℝ)*b/x := by positivity
    have ha := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (p:ℝ)-1 by linarith)
    have hb' := mul_le_mul_of_nonneg_left hLow (show 0 ≤ (p:ℝ)+5 by linarith)
    have hc := mul_le_mul_of_nonneg_right hfac (mul_nonneg hpp.le hPos)
    let y := (scaleBudget p d:ℝ)*b/x
    change (p:ℝ)/((p:ℝ)+40)*log (log x) ≤ y
    have hw : ((p:ℝ)-1)*p^2*log (log x) ≤ ((p:ℝ)-1)*p*((p:ℝ)+40)*y := by
      dsimp [y]; nlinarith only [ha,hb',hc]
    have hcanc : 0 < ((p:ℝ)-1)*p := mul_pos (by linarith) hpp
    have hgoal : (p:ℝ)*log (log x) ≤ ((p:ℝ)+40)*y := by
      apply (le_of_mul_le_mul_left _ hcanc)
      nlinarith only [hw]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith only [hgoal])



end
end EpsNets3D
