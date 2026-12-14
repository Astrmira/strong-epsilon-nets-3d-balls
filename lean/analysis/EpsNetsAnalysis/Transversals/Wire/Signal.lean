module

public import EpsNetsAnalysis.Transversals.Wire.Lead

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

namespace Code
variable (c : Code A)

def bit (x : A) (i : ℕ) : ℝ := if i ∈ c.word x then 1 else 0

def signal (x : A) (t : ℝ) := ∑ i ∈ range c.size, t^(3*i)*c.bit x i

def tail (x y : A) (k : ℕ) (t : ℝ) :=
  ∑ i ∈ range c.size, t^(3*i-k)*(c.bit x i - c.bit y i)

theorem bit_ne {x y : A} {i : ℕ} :
    c.bit x i ≠ c.bit y i ↔ mism (c.word x) (c.word y) i := by
  unfold bit mism
  split_ifs <;> simp_all

theorem signal_cont (x : A) : Continuous (c.signal x) := by
  unfold signal
  exact continuous_finsetSum _ fun i _ => (continuous_id.pow _).mul continuous_const

@[simp] theorem signal_zero (x : A) : c.signal x 0=0 := by
  apply sum_eq_zero
  intro i _
  by_cases a : i ∈ c.word x
  · rw [zero_pow (Nat.mul_pos (by decide) (c.digit_lt _ _ a).1).ne',zero_mul]
  simp [bit,a]

theorem tail_cont (x y : A) (k : ℕ) : Continuous (c.tail x y k) := by
  unfold tail
  exact continuous_finsetSum _ fun i _ => (continuous_id.pow _).mul continuous_const

theorem at_least {x y : A} (p : ∀ i, mism (c.word x) (c.word y) i → k ≤ 3*i) (t : ℝ) :
    c.signal x t - c.signal y t = t^k * c.tail x y k t := by
  unfold signal tail
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←mul_sub,←mul_assoc,←pow_add]
  by_cases a : c.bit x i = c.bit y i
  · rw [a,sub_self,mul_zero,mul_zero]
  rw [Nat.add_sub_of_le (p i (c.bit_ne.mp a))]

theorem signal_div {x y : A} (p : ∀ i, mism (c.word x) (c.word y) i → k ≤ 3*i) :
    DivBy (fun t => c.signal x t - c.signal y t) k :=
  ⟨_,(c.tail_cont _ _ _).continuousAt,c.at_least p⟩

theorem first_ne {x y : A} (h : mism (c.word x) (c.word y) e)
    (p : ∀ i, mism (c.word x) (c.word y) i → e ≤ i) : c.tail x y (3*e) 0 ≠ 0 := by
  have a : e < c.size :=
    h.elim (fun l => (c.digit_lt _ _ l.1).2) (fun l => (c.digit_lt _ _ l.1).2)
  unfold tail
  rw [sum_eq_single_of_mem e (mem_range.mpr a),Nat.sub_self,pow_zero,one_mul]
  · exact sub_ne_zero.mpr (c.bit_ne.mpr h)
  intro i _ n
  by_cases r : c.bit x i=c.bit y i
  · rw [r,sub_self,mul_zero]
  have l := p i (c.bit_ne.mp r)
  rw [zero_pow (show 3*i-3*e≠0 by omega),zero_mul]

theorem signal_square {x y : A} (h : mism (c.word x) (c.word y) e) :
    ∃ j ≤ e, Lead (fun t => (c.signal x t - c.signal y t)^2) (3*j+3*j) := by
  have a : ∃ i, mism (c.word x) (c.word y) i := ⟨e,h⟩
  let j := Nat.find a
  have hj : mism (c.word x) (c.word y) j := Nat.find_spec a
  have p : ∀ i, mism (c.word x) (c.word y) i → j ≤ i := fun _ b => Nat.find_min' a b
  refine ⟨j,p _ h,fun t => c.tail x y (3*j) t ^ 2,
    (c.tail_cont _ _ _).continuousAt.pow _,sq_pos_of_ne_zero (c.first_ne hj p),?_⟩
  intro t
  dsimp only
  rw [c.at_least (k:=3*j) (x:=x) (y:=y) (fun i u => Nat.mul_le_mul_left _ (p i u)),
    mul_pow,pow_two (t ^ _),pow_add]

end Code

end Wire

end
end EpsNets3D.Transversals.Switch
