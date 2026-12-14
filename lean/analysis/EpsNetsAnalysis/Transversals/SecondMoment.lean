module

public import EpsNetsAnalysis.Transversals.Alteration

@[expose] public section

namespace EpsNets3D.Transversals
noncomputable section
open scoped Classical
open Finset

/-- 有限分布上的二阶矩下界。Z 非零时配方，Z 为零时单独保留零贡献。 -/
theorem tail_square {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (Z : Ω → ℝ) (hz : ∀ x, 0 ≤ Z x) :
    (∑ x, p x * Z x)^2 ≤ (∑ x, if 0 < Z x then p x else 0) * ∑ x, p x * (Z x)^2 := by
  let a := ∑ x, p x * Z x
  let b := ∑ x, p x * (Z x)^2
  by_cases pos : ∃ x, 0 < p x * (Z x)^2
  · obtain ⟨x,h⟩ := pos
    have bp : 0 < b := h.trans_le (single_le_sum
      (f := fun y => p y * (Z y)^2) (fun y _ => mul_nonneg (hp y) (sq_nonneg _)) (mem_univ x))
    have e (y : Ω) : 2*a*b*(p y * Z y) - a^2*(p y * (Z y)^2) ≤
        b^2*(if 0 < Z y then p y else 0) := by
      split
      · nlinarith only [mul_nonneg (hp y) (sq_nonneg (b-a*Z y))]
      · rename_i no
        rw [le_antisymm (not_lt.mp no) (hz y)]
        simp
    have all := sum_le_sum (s := univ) fun y _ => e y
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at all
    change 2*a*b*a - a^2*b ≤ _ at all
    change a^2 ≤ _ * b
    apply le_of_mul_le_mul_right _ bp
    linarith only [all]
  · push Not at pos
    have z (x : Ω) : p x * Z x = 0 := by
      have zero := le_antisymm (pos x) (mul_nonneg (hp x) (sq_nonneg _))
      rw [mul_eq_zero] at zero
      rcases zero with e|e
      · rw [e,zero_mul]
      · rw [sq_eq_zero_iff.mp e,mul_zero]
    rw [sum_eq_zero (fun x _ => z x),zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sum_nonneg fun x _ => by split; exact hp x; exact le_rfl)
      (sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _))

/-- 第九章两种开关表共用的截断二阶矩估计。J 为前驱个数，
e 为截断高度。并不假设成功事件共同独立。 -/
theorem truncated_tail {Ω ι : Type} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hit : Ω → ι → Prop)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {e : ℝ} (ep : 0 < e)
    (small : (Fintype.card ι : ℝ)^2 * e ≤ 2)
    (first : ∀ i, 2 * u i ≤ (Fintype.card ι : ℝ) * ∑ x, if hit x i then p x else 0)
    (pair : ∀ i j, i ≠ j →
      (∑ x, if hit x i ∧ hit x j then p x else 0) ≤ u i * u j) :
    let P := ∑ x, if ∃ i, hit x i then p x else 0
    min e ((∑ i, u i)/(Fintype.card ι:ℝ)) ≤ P ∧
    (∑ i, min (u i / e) 1) ≤ (Fintype.card ι:ℝ) * min (P/e) 1 := by
  classical
  intro P
  let N := (Fintype.card ι:ℝ)
  let X := fun x i => if hit x i then (1:ℝ) else 0
  let Z := fun x => ∑ i, X x i
  let μ := ∑ x, p x * Z x
  let M := ∑ x, p x * (Z x)^2
  let A := ∑ i, u i
  have np : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := ι)
  have ap : 0 ≤ A := sum_nonneg fun i _ => hu i
  have zp (x) : 0 ≤ Z x := sum_nonneg fun i _ => by unfold X; split <;> norm_num
  have mp : 0 ≤ μ := sum_nonneg fun x _ => mul_nonneg (hp x) (zp x)
  have pp : 0 ≤ P := sum_nonneg fun x _ => by split; exact hp x; exact le_rfl
  have iffZ (x) : 0 < Z x ↔ ∃ i, hit x i := by
    constructor
    · intro h
      by_contra! bad
      simp [Z,X,bad] at h
    · rintro ⟨i,hi⟩
      exact (show 0 < X x i by simp [X,hi]).trans_le
        (single_le_sum (f := X x) (fun j _ => by unfold X;split <;> norm_num) (mem_univ i))
  have cs : μ^2 ≤ P*M := by
    have a := tail_square hp Z zp
    simp_rw [iffZ] at a
    exact a
  let v := fun i => ∑ x, if hit x i then p x else 0
  have mu : μ = ∑ i, v i := by
    unfold μ Z
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [X,v]
  have low : 2*A ≤ N*μ := by
    unfold A
    rw [mu,mul_sum,mul_sum]
    exact sum_le_sum fun i _ => first i
  have upper : M ≤ μ + A^2 := by
    have pair' (i j) : (∑ x, p x * (X x i * X x j)) ≤
        (if i = j then v i else 0) + u i * u j := by
      by_cases eq : i = j
      · subst j
        have eq : (∑ x, p x * (X x i * X x i)) = v i :=
          sum_congr rfl fun x _ => by by_cases c : hit x i <;> simp [X,c]
        rw [eq,ite_eq_left rfl]
        exact le_add_of_nonneg_right (mul_nonneg (hu i) (hu i))
      · rw [ite_eq_right eq,zero_add]
        apply le_trans _ (pair i j eq)
        apply sum_le_sum
        intro x _
        by_cases a : hit x i <;> by_cases b : hit x j <;> simp [X,a,b]
    have eq : M = ∑ i, ∑ j, ∑ x, p x * (X x i * X x j) := by
      unfold M Z
      simp_rw [sq,sum_mul_sum,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [eq]
    apply le_trans (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => pair' i j)
    rw [mu,show A = ∑ i, u i from rfl,sq,sum_mul_sum]
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,le_refl]
  have cut : min e (A/N) ≤ P := by
    let c := min e (A/N)
    have cp : 0 ≤ c := le_min ep.le (div_nonneg ap np.le)
    have ca : c*N ≤ A := (le_div_iff₀ np).mp (min_le_right _ _)
    have cm : 2*c ≤ μ := le_of_mul_le_mul_right (by linarith only [ca,low]) np
    have cn : N^2*c ≤ 2 := (mul_le_mul_of_nonneg_left (min_le_left e (A/N))
      (sq_nonneg N)).trans small
    by_cases z : μ = 0
    · change c ≤ P
      linarith
    have up : c * (μ+A^2) ≤ μ^2 := by
      have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2) cp
      have b := mul_le_mul_of_nonneg_right cn (sq_nonneg μ)
      have d := mul_le_mul_of_nonneg_right cm mp
      linarith only [a,b,d]
    have dp : 0 < μ + A^2 := add_pos_of_pos_of_nonneg (lt_of_le_of_ne mp (Ne.symm z)) (sq_nonneg _)
    exact le_of_mul_le_mul_right (up.trans (cs.trans (mul_le_mul_of_nonneg_left upper pp))) dp
  refine ⟨cut,?_⟩
  have cap : (∑ i, min (u i / e) 1) ≤ N := by
    apply le_trans (sum_le_sum (s := univ) fun i _ => min_le_right (u i/e) 1)
    simp [N]
  by_cases full : e ≤ P
  · rw [min_eq_right ((le_div_iff₀ ep).mpr (by simpa using full)),mul_one]
    exact cap
  · have rare : P < e := not_le.mp full
    have l : A ≤ P*N := (div_le_iff₀ np).mp (le_of_not_gt fun t => cut.not_gt (lt_min rare t))
    rw [min_eq_left ((div_le_iff₀ ep).mpr (by simpa using rare.le))]
    apply le_trans (sum_le_sum (s := univ) fun i _ => min_le_left (u i/e) 1)
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← mul_assoc,mul_comm (Fintype.card ι:ℝ)]
    exact mul_le_mul_of_nonneg_right l (by positivity)

end
end EpsNets3D.Transversals
