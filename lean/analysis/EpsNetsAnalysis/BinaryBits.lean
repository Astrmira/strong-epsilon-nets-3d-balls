module

public import EpsNetsAnalysis.BinaryPrimal

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset


/-- 带符号的二进有理数。分母为 2^m，分子绝对值至多 2^(2m)。 -/
def Bits (m : ℕ) (x : ℝ) := (∃ z : ℤ, x * 2^m = z) ∧ |x| ≤ 2^m

namespace Bits
variable {m n : ℕ} {x y : ℝ}

theorem numerator (h : Bits m x) : ∃ z : ℤ, |z| ≤ 2^(2*m) ∧ x = (z:ℝ)/2^m := by
  obtain ⟨⟨z,e⟩,le⟩ := h
  refine ⟨z,?_,(eq_div_iff (by positivity)).mpr e⟩
  have l : |(z:ℝ)| ≤ 2^(2*m) := by
    rw [← e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^m),Nat.mul_comm 2 m,pow_mul,sq]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  exact_mod_cast l

theorem mono (h : Bits m x) (l : m ≤ n) : Bits n x := by
  obtain ⟨⟨z,e⟩,le⟩ := h
  refine ⟨⟨z*2^(n-m),?_⟩,le.trans (pow_le_pow_right₀ (by norm_num) l)⟩
  push_cast
  rw [← e,mul_assoc,← pow_add,Nat.add_sub_of_le l]

theorem zero : Bits 0 0 := ⟨⟨0,by simp⟩,by simp⟩
theorem one : Bits 0 1 := ⟨⟨1,by simp⟩,by simp⟩
theorem pos (n : ℕ) : Bits n (2^n) :=
  ⟨⟨2^n*2^n,by push_cast; rfl⟩,(abs_of_pos (by positivity)).le⟩
theorem neg (n : ℕ) : Bits n (1/2^n) := by
  refine ⟨⟨1,by simp⟩,?_⟩
  have a : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  exact one_le_mul_of_one_le_of_one_le a a

theorem mul (h : Bits m x) (g : Bits n y) : Bits (m+n) (x*y) := by
  obtain ⟨⟨a,e⟩,l⟩ := h
  obtain ⟨⟨b,f⟩,u⟩ := g
  refine ⟨⟨a*b,?_⟩,?_⟩
  · rw [Int.cast_mul,← e,← f,pow_add]
    ring
  rw [abs_mul,pow_add]
  exact mul_le_mul l u (abs_nonneg _) (by positivity)

theorem pow (h : Bits m x) (k : ℕ) : Bits (m*k) (x^k) := by
  obtain ⟨⟨a,e⟩,l⟩ := h
  refine ⟨⟨a^k,by rw [Int.cast_pow,← e,pow_mul,mul_pow]⟩,?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) l k

theorem add (h : Bits m x) (g : Bits n y) : Bits (m+n+1) (x+y) := by
  obtain ⟨⟨a,e⟩,l⟩ := h.mono (Nat.le_add_right m n)
  obtain ⟨⟨b,f⟩,u⟩ := g.mono (Nat.le_add_left n m)
  refine ⟨⟨(a+b)*2,?_⟩,?_⟩
  · push_cast
    rw [pow_succ,← e,← f,← add_mul,mul_assoc]
  rw [pow_succ]
  exact (abs_add_le x y).trans (by linarith only [l,u])

theorem sub (h : Bits m x) (g : Bits n y) : Bits (m+n+1) (x-y) := by
  rw [sub_eq_add_neg]
  apply h.add
  obtain ⟨⟨b,f⟩,u⟩ := g
  exact ⟨⟨-b,by rw [neg_mul,Int.cast_neg,f]⟩,by rwa [abs_neg]⟩

theorem two : Bits 1 2 := by simpa using pos 1

end Bits

theorem A_bits (d n : ℕ) : Bits (6*8^d) (A d n) := by
  induction d generalizing n with
  | zero => exact Bits.one.mono (by decide)
  | succ d ih =>
    rw [A]
    split
    · rw [add_zero]
      exact (ih _).mono (by rw [pow_succ]; omega)
    apply ((ih (n/2)).add (Bits.two.mul (Bits.neg (4*8^(d+1))))).mono
    have : 0 < (8:ℕ)^d := by positivity
    rw [pow_succ]
    omega

theorem B_bits (d n : ℕ) : Bits (3*8^d) (B d n) :=
  (Bits.pos (Z d n)).mono (by have := Z_bound d n; omega)

theorem v_bits (d n : ℕ) : Bits (6*8^d) (v d n) := by
  unfold v V B
  rw [← pow_mul]
  exact (Bits.neg _).mono (by have := Z_bound d n; omega)

theorem X_bits (d : ℕ) (r : Label) : Bits (21*8^d) (X d r) := by
  unfold X
  rw [div_eq_mul_one_div,show (4:ℝ) = 2^2 by norm_num]
  apply ((A_bits _ _).sub (((Bits.neg (4*8^(d-r.1))).pow 3).mul (Bits.neg 2))).mono
  have := Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.sub_le d r.1)
  have : 0 < (8:ℕ)^d := by positivity
  omega

theorem Y_bits (d : ℕ) (r : Label) : Bits (11*8^d) (Y d r) := by
  apply ((B_bits _ _).mul ((Bits.neg (4*8^(d-r.1))).pow 2)).mono
  have := Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.sub_le d r.1)
  omega


theorem planar_bits (d : ℕ) (r : Label) (q : Cell) :
    let m := 22*8^d
    Bits m (X d r) ∧ Bits m (Y d r) ∧ Bits m (Y d r ^ 2) ∧ Bits m (A d q.1) ∧
    Bits m (B d q.2) ∧ Bits m (V d q.2) ∧ Bits m (v d q.2 ^ 2) := by
  dsimp only
  exact ⟨(X_bits _ _).mono (by omega),(Y_bits _ _).mono (by omega),
    ((Y_bits _ _).pow _).mono (by omega),(A_bits _ _).mono (by omega),
    (B_bits _ _).mono (by omega),((B_bits d q.2).pow 2).mono (by omega),
    ((v_bits _ _).pow _).mono (by omega)⟩

def fine (d : ℕ) : ℝ := 1/2^(16*8^d)

theorem fine_small (d : ℕ) : 0 < fine d ∧ fine d ≤ 1/4 := by
  have h : (4:ℝ) ≤ 2^(16*8^d) := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by have : 0 < (8:ℕ)^d := (by positivity); omega)
  exact ⟨by unfold fine; positivity,one_div_le_one_div_of_le (by norm_num) h⟩

theorem fine_safe (d : ℕ) (q : Cell) (r : Label) :
    fine d * (Y d r ^ 2)^2 ≤ (Y d r / B d q.2)/2 := by
  let M : ℝ := 2^(3*8^d)
  have p := Y_pos d r
  have s := B_pos d q.2
  have a : Y d r ≤ M := by
    apply le_trans _ ((le_abs_self _).trans (B_bits d (corner d r).2).2)
    unfold Y
    exact mul_le_of_le_one_right (B_pos _ _).le
      (pow_le_one₀ (σ_pos _).le (by linarith [σ_le (d-r.1)]))
  have b : B d q.2 ≤ M := (le_abs_self _).trans (B_bits _ _).2
  have m : 2*M^3*M ≤ 2^(16*8^d) := by
    unfold M
    rw [← pow_mul,← pow_succ',← pow_add]
    have : 0 < (8:ℕ)^d := (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have u := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le a 3)
    (by norm_num : (0:ℝ) ≤ 2)) b s.le (by unfold M; positivity)
  unfold fine
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (u.trans m) p.le, u.trans m]

end
end EpsNets3D.BinaryGrid
