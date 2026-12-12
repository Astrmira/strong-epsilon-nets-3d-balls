module

public import EpsNetsAnalysis.BinaryPlanar
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

/-- 所有球都与横轴相切、包含同一给定点，半径处于同一个开区间。 -/
def Restricted (δ : ℝ) (C : ContinuousBall3 ℝ) : Prop :=
  C.rSq = C.cy^2 + C.cz^2 ∧ C.contains (0,0,1) ∧
  1-δ < Real.sqrt C.rSq ∧ Real.sqrt C.rSq < 1

def cylinder (p : ℝ × ℝ × ℝ) : Prop := 2*p.2.2 = p.2.1^2

def lift (t l x y : ℝ) : ℝ × ℝ × ℝ := (2*t^2*l*x,2*t*l*y,2*t^2*l^2*y^2)

def ballPoint (d : ℕ) (t l : ℝ) (r : Label) := lift t l (X d r) (Y d r ^ 2)

theorem on_cylinder (d : ℕ) (t l : ℝ) (r : Label) : cylinder (ballPoint d t l r) := by
  unfold cylinder ballPoint lift
  dsimp only
  ring

theorem z_pos {t b : ℝ} (ht : 0 < t ∧ t ≤ 1/2) (hb : 0 < b ∧ b ≤ 1) :
    0 < 1-t^2*b^2 := by
  have h : t^2*b^2 ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 1 by nlinarith) (sq_nonneg t)]
  linarith

def cap (t l a b : ℝ) (ht : 0 < t ∧ t ≤ 1/2) (hb : 0 < b ∧ b ≤ 1) :
    ContinuousBall3 ℝ :=
  ⟨2*t^2*l*a,2*t^3*l*b,1-t^2*b^2,(2*t^3*l*b)^2+(1-t^2*b^2)^2,
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (z_pos ht hb))⟩

def power (C : ContinuousBall3 ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - C.cx)^2 + (p.2.1-C.cy)^2 + (p.2.2-C.cz)^2 - C.rSq

theorem contains_power (C : ContinuousBall3 ℝ) (p : ℝ × ℝ × ℝ) :
    C.contains p ↔ power C p < 0 := by
  simp only [ContinuousBall3.contains,power, sq,sub_neg]

theorem cap_identity {t l a b : ℝ} (ht : 0 < t ∧ t ≤ 1/2) (hb : 0 < b ∧ b ≤ 1)
    (x y : ℝ) :
    power (cap t l a b ht hb) (lift t l x y) =
      4*t^4*l^2*(disc a b x y + l^2*y^4) := by
  simp only [cap, power, lift, disc]
  ring

theorem cap_restricted {t l a b δ : ℝ} (ht : 0 < t ∧ t ≤ 1/2) (hb : 0 < b ∧ b ≤ 1)
    (ha : 1 ≤ a ∧ a < 2) (hl : 0 < l ∧ l ≤ 1/4) (hδ : t^2 < δ) :
    Restricted δ (cap t l a b ht hb) := by
  have ht2 : t^2 ≤ 1/4 := by nlinarith
  have ht4 : t^4 ≤ 1/16 := by nlinarith [mul_self_le_mul_self (sq_nonneg t) ht2]
  have hl2 : l^2 ≤ 1/16 := by nlinarith
  have hu : t^2*b^2 ≤ t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 1 by nlinarith) (sq_nonneg t)]
  have hk : 4*t^4*l^2 ≤ 1/64 := by
    linarith only [mul_le_mul ht4 hl2 (sq_nonneg l) (by norm_num)]
  have hk' : 0 ≤ 4*t^4*l^2 := by positivity
  have hp : 0 < t^2*b^2 := mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos hb.1)
  let C := cap t l a b ht hb
  have e : C.rSq = 1 - t^2*b^2*(2-t^2*b^2-4*t^4*l^2) := by dsimp [C,cap]; ring
  have hR : C.rSq < 1 := by
    rw [e]
    exact sub_lt_self _ (mul_pos hp (by linarith))
  have hR' : 1-t^2*b^2 ≤ Real.sqrt C.rSq := by
    have h : (1-t^2*b^2)^2 ≤ C.rSq := le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt C.rSq_pos.le).symm) (Real.sqrt_nonneg _)
  refine ⟨rfl, ?_, (show 1-δ < 1-t^2*b^2 by linarith).trans_le hR', ?_⟩
  · rw [contains_power]
    have e' : power C (0,0,1) = 4*t^4*l^2*a^2 + 2*t^2*b^2 - 1 := by
      simp only [C,cap,power]; ring
    change power C _ < _
    rw [e']
    linarith only [mul_le_mul_of_nonneg_left (show a^2 ≤ 4 by nlinarith) hk',hk,hu,ht2]
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hR)

theorem tangent_unique {δ : ℝ} {C : ContinuousBall3 ℝ} (h : Restricted δ C) (x : ℝ) :
    power C (x,0,0) = (x-C.cx)^2 := by
  simp only [power,h.1]
  ring

/-- 对有限表的每一项同时取正余量。倒数形式允许选取有理数。 -/
theorem uniform_scale (d : ℕ) :
    ∃ n : ℕ, let l : ℝ := 1/(n+1:ℝ)
             (0 < l ∧ l ≤ 1/4) ∧ ∀ q ∈ cells d, ∀ r ∈ labels d,
               l * (Y d r ^ 2)^2 ≤ (Y d r / B d q.2)/2 := by
  let cost := fun z : Cell × Label => 2 * (Y d z.2 ^ 2)^2 / (Y d z.2 / B d z.1.2)
  let D := cells d ×ˢ labels d
  obtain ⟨n,hn⟩ := exists_nat_gt (4 + ∑ z ∈ D, cost z)
  have hp (z : Cell × Label) (_hz : z ∈ D) : 0 ≤ cost z := by
    have := Y_pos d z.2
    have := B_pos d z.1.2
    unfold cost
    positivity
  have h4 : (4:ℝ) ≤ n := by linarith [sum_nonneg hp]
  refine ⟨n,⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩,?_⟩
  intro q hq r hr
  have h := single_le_sum hp (show (q,r) ∈ D from mem_product.mpr ⟨hq,hr⟩)
  have he : 2 * (Y d r ^ 2)^2 / (Y d r / B d q.2) ≤ n+1 := by
    change cost (q,r) ≤ _
    linarith
  rw [div_le_iff₀ (div_pos (Y_pos d r) (B_pos d q.2))] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem ball_signs {d : ℕ} {t l : ℝ} {r : Label} {q : Cell}
    (hr : r ∈ labels d) (hq : q ∈ cells d) (ht : 0 < t ∧ t ≤ 1/2) (hl : 0 < l)
    (hs : l * (Y d r ^ 2)^2 ≤ (Y d r / B d q.2)/2) :
    let C := cap t l (A d q.1) (v d q.2) ht (v_range _ _)
    (hit d q r → power C (ballPoint d t l r) < 0) ∧
    (¬ hit d q r → 0 < power C (ballPoint d t l r)) := by
  dsimp only [ballPoint]
  rw [cap_identity]
  have h := ellipse_signs hr hq
  have factor : 0 < 4*t^4*l^2 := by have := ht.1; positivity
  constructor
  · intro hh
    apply mul_neg_of_pos_of_neg factor
    have e := mul_self_le_mul_self (by positivity) hs
    linarith only [e, h.1 hh, sq_nonneg (Y d r / B d q.2)]
  · intro miss
    exact mul_pos factor (add_pos_of_pos_of_nonneg (h.2 miss) (by positivity))

def restrictedContains (δ : ℝ) (C : {C // Restricted δ C}) (p : ℝ × ℝ × ℝ) := C.val.contains p

theorem ball_rep (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t l : ℝ, Represents (restrictedContains δ) d (ballPoint d t l) ∧
      Represents ContinuousBall3.contains d (ballPoint d t l) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ + 2)
  let t := 1 / (n+1 : ℝ)
  have h2 : 2 ≤ (n:ℝ) := by linarith [show 0 < 1/δ by positivity]
  have ht : 0 < t ∧ t ≤ 1/2 := ⟨by unfold t; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have htd : t < δ := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    have h' : 1/δ < (n:ℝ) := by linarith
    rw [div_lt_iff₀ hδ] at h'
    linarith
  have htd' : t^2 < δ := by nlinarith [ht.1,ht.2]
  obtain ⟨k,hl,hs⟩ := uniform_scale d
  let l := 1/((k:ℝ)+1)
  have rep : Represents (restrictedContains δ) d (ballPoint d t l) := by
    intro q hq
    refine ⟨⟨cap t l (A d q.1) (v d q.2) ht (v_range _ _),
      cap_restricted ht (v_range _ _) (A_range _ _) hl htd'⟩,?_⟩
    intro r hr
    have h := ball_signs hr hq ht hl.1 (hs q hq r hr)
    unfold restrictedContains
    rw [contains_power]
    exact ⟨fun e => by_contra fun hn => (h.2 hn).not_ge e.le, h.1⟩
  refine ⟨t,l,rep,?_⟩
  intro q hq
  obtain ⟨C,h⟩ := rep q hq
  exact ⟨C.val,h⟩

end
end EpsNets3D.BinaryGrid
