module

public import EpsNetsAnalysis.BinaryGrid

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset

/-- 直接展开二进制数位。横坐标的低位权重随深度缩小，纵坐标指数的高位权重放大。 -/
def σ (j : ℕ) : ℝ := 1 / 2^(4*8^j)

def A : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d+1, n => A d (n/2) + if n%2 = 0 then 0 else 2*σ (d+1)

def Z : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n => 8*Z d (n/2) + 18*(n%2)

def B (d n : ℕ) : ℝ := 2^(Z d n)

theorem σ_pos (j : ℕ) : 0 < σ j := by unfold σ; positivity

theorem σ_le (j : ℕ) : σ j ≤ 1/16 := by
  have h : (2:ℝ)^4 ≤ 2^(4*8^j) := pow_le_pow_right₀ (by norm_num)
    (by have h : 0 < (8:ℕ)^j := (by positivity); omega)
  norm_num at h
  exact one_div_le_one_div_of_le (by norm_num) h

theorem σ_decay (j : ℕ) : 16 * σ (j+1) ≤ σ j ^ 3 := by
  have h : 4 + 4*8^j*3 ≤ 4*8^(j+1) := by
    rw [pow_succ]; have : 0 < (8:ℕ)^j := (by positivity); omega
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  rw [pow_add,pow_mul (2:ℝ) (4*8^j) 3] at e
  norm_num at e
  unfold σ
  rw [div_pow,one_pow,mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using e)

theorem σ_cube (j : ℕ) : σ j ^ 3 ≤ σ j := by
  have h := σ_le j
  exact pow_le_of_le_one (σ_pos j).le (by linarith) (by decide)

theorem σ_step (j : ℕ) : 16 * σ (j+1) ≤ σ j := (σ_decay j).trans (σ_cube j)

theorem σ_anti {i j : ℕ} (h : i ≤ j) : σ j ≤ σ i := by
  induction h with
  | refl => exact le_rfl
  | @step k h ih => linarith [σ_step k, σ_pos (k+1)]

private theorem A_step (d n : ℕ) :
    A d (n/2) ≤ A (d+1) n ∧ A (d+1) n ≤ A d (n/2) + 2*σ (d+1) := by
  rw [A]; split <;> constructor <;> linarith [σ_pos (d+1)]

theorem A_range (d n : ℕ) : 1 ≤ A d n ∧ A d n < 2 := by
  suffices 1 ≤ A d n ∧ A d n + σ d ≤ 2 by
    exact ⟨this.1,by linarith [this.2,σ_pos d]⟩
  induction d generalizing n with
  | zero => rw [A]; constructor <;> linarith [σ_le 0]
  | succ d ih =>
    obtain ⟨l,h⟩ := ih (n/2)
    obtain ⟨lo,hi⟩ := A_step d n
    exact ⟨l.trans lo,by linarith [σ_step d,σ_pos (d+1)]⟩

private theorem A_diff {d n m : ℕ} (h : n < m) (hm : m < 2^d) :
    A d n + 2*σ d ≤ A d m := by
  induction d generalizing n m with
  | zero => simp at hm; omega
  | succ d ih =>
    rw [pow_succ] at hm
    by_cases e : n/2 = m/2
    · rw [A,A,e,ite_eq_left (by omega : n%2 = 0),ite_eq_right (by omega : m%2 ≠ 0)]
      simp
    · have h' := ih (n := n/2) (m := m/2) (by omega) (by omega)
      linarith [(A_step d n).2,(A_step d m).1,σ_step d,σ_pos (d+1)]

theorem A_tail (i j n : ℕ) :
    A j (n/2^i) ≤ A (j+i) n ∧ A (j+i) n ≤ A j (n/2^i) + 4*σ (j+1) := by
  induction i generalizing j with
  | zero => simp only [pow_zero,Nat.div_one,Nat.add_zero]; constructor <;> linarith [σ_pos (j+1)]
  | succ i ih =>
    rw [show j+(i+1) = j+1+i by omega,pow_succ,← Nat.div_div_eq_div_mul]
    obtain ⟨l,h⟩ := ih (j+1)
    obtain ⟨lo,hi⟩ := A_step j (n/2^i)
    exact ⟨lo.trans l, by linarith [σ_step (j+1),σ_pos (j+2)]⟩

theorem A_gap {i j n m : ℕ} (h : n/2^i < m/2^i) (hm : m < 2^(j+i)) :
    A (j+i) n + σ j ≤ A (j+i) m := by
  rw [pow_add, ← Nat.div_lt_iff_lt_mul (by positivity)] at hm
  linarith [A_diff h hm,(A_tail i j n).2,(A_tail i j m).1,σ_step j,σ_pos (j+1)]

theorem A_mono {d n m : ℕ} (h : n ≤ m) (hm : m < 2^d) : A d n ≤ A d m := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · linarith [A_diff h hm, σ_pos d]

private theorem Z_diff {d n m : ℕ} (h : n < m) (hm : m < 2^d) :
    Z d n + 18 ≤ Z d m := by
  induction d generalizing n m with
  | zero => simp at hm; omega
  | succ d ih =>
    rw [pow_succ] at hm
    rw [Z,Z]
    by_cases e : n/2 = m/2
    · rw [e]; omega
    · have h' := ih (n := n/2) (m := m/2) (by omega) (by omega)
      omega

theorem Z_tail (i j n : ℕ) :
    8^j * Z i (n/2^j) ≤ Z (i+j) n ∧
    3*Z (i+j) n + 8 ≤ 3*(8^j * Z i (n/2^j)) + 8*8^j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    obtain ⟨l,h⟩ := ih (n/2)
    rw [← Nat.add_assoc, Z, pow_succ' (2:ℕ),← Nat.div_div_eq_div_mul,
      pow_succ' (8:ℕ),Nat.mul_assoc 8 (8^j)]
    constructor <;> omega

theorem Z_gap {i j n m : ℕ} (h : n/2^j < m/2^j) (hm : m < 2^(i+j)) :
    Z (i+j) n + 12*8^j ≤ Z (i+j) m := by
  rw [pow_add, ← Nat.div_lt_iff_lt_mul (by positivity)] at hm
  have e := Nat.mul_le_mul_left (8^j) (Z_diff h hm)
  rw [Nat.mul_add, Nat.mul_comm _ 18] at e
  have h1 := (Z_tail i j n).2
  have h2 := (Z_tail i j m).1
  omega

theorem Z_bound (d n : ℕ) : 3*Z d n + 8 ≤ 8*8^d := by
  simpa [Z] using (Z_tail 0 d n).2

theorem B_one (d n : ℕ) : 1 ≤ B d n := one_le_pow₀ (by norm_num)
theorem B_pos (d n : ℕ) : 0 < B d n := lt_of_lt_of_le zero_lt_one (B_one d n)

theorem B_mono {d n m : ℕ} (h : n ≤ m) (hm : m < 2^d) : B d n ≤ B d m := by
  apply pow_le_pow_right₀ (by norm_num)
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · have := Z_diff h hm; omega

theorem B_gap {i j n m : ℕ} (h : n/2^j < m/2^j) (hm : m < 2^(i+j)) :
    B (i+j) n ≤ σ j ^ 3 * B (i+j) m := by
  have e := Z_gap h hm
  unfold B σ
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity),
      ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega

theorem B_close {i j n m : ℕ} (h : n/2^j = m/2^j) :
    σ j * B (i+j) m ≤ B (i+j) n := by
  have e := (Z_tail i j n).1
  rw [h] at e
  have f := (Z_tail i j m).2
  unfold σ B
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega

end
end EpsNets3D.BinaryGrid
