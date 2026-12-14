module

public import EpsNetsAnalysis.Transversals.Mix.Wired

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

/-- 输入高度和输出指数分别编码。上界使拼接不需要重新枚举表族。 -/
structure Code (A : Type) where
  h : A → ℕ
  word : A → Finset ℕ
  size : ℕ
  height_inj : Function.Injective h
  word_inj : Function.Injective word
  height_lt : ∀ a, h a < size
  digit_lt : ∀ a, ∀ i ∈ word a, 0 < i ∧ i < size

def mism (u v : Finset ℕ) (e : ℕ) := (e ∈ u ∧ e ∉ v) ∨ (e ∈ v ∧ e ∉ u)

theorem mism_of_ne {u v : Finset ℕ} (h : u ≠ v) : ∃ e, mism u v e := by
  by_contra! a
  apply h
  ext e
  unfold mism at a
  specialize a e
  tauto

@[simp] theorem mism_self (u : Finset ℕ) (e : ℕ) : ¬mism u u e := by simp [mism]

/-- 两种严格比较都保留一个整数单位的余量。 -/
structure Fits (c : Code A) (G : Chip A) : Prop where
  yes : ∀ x y z, z ∈ G.hit x y → c.h x < c.h z ∧
    ∀ e, mism (c.word (G.move z)) (c.word y) e → 2*c.h z < 2*c.h x+3*e
  no : ∀ x y z, z ∉ G.hit x y → c.h x < c.h z →
    ∃ e, mism (c.word (G.move z)) (c.word y) e ∧ 2*c.h x+3*e < 2*c.h z

def single : Code Unit where
  h _ := 0
  word _ := ∅
  size := 1
  height_inj := Function.injective_of_subsingleton _
  word_inj := Function.injective_of_subsingleton _
  height_lt := by simp
  digit_lt := by simp

theorem single_fits : Fits single (idle Unit) where
  yes := by simp [idle]
  no := by simp [single]

def val3 (i : Fin m) : ℕ := 3^i.val

theorem val3_gap {x z : Fin m} (lt : x < z) : 3*val3 x ≤ val3 z := by
  unfold val3
  rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) lt

theorem val3_mono : StrictMono (val3 (m:=m)) := by
  intro x z lt
  have : 0 < val3 x := by unfold val3; positivity
  have := val3_gap lt
  omega

def digit (m : ℕ) : Code (Fin m) where
  h := val3
  word i := {val3 i}
  size := 3^m
  height_inj := val3_mono.injective
  word_inj := by intro i j e; exact val3_mono.injective (singleton_inj.mp e)
  height_lt i := pow_lt_pow_right₀ (by decide) i.isLt
  digit_lt i e he := by
    rw [mem_singleton] at he
    exact he ▸ (show 0 < val3 i ∧ val3 i < 3^m from
      ⟨by unfold val3; positivity,pow_lt_pow_right₀ (by decide) i.isLt⟩)

theorem digit_fits (G : Chip (Fin m)) (u : ∀ x y, G.hit x y = pulled G.move x y) :
    Fits (digit m) G where
  yes x y z h := by
    rw [u,pulled_mem] at h
    refine ⟨val3_mono h.1,?_⟩
    intro e he
    rcases h.2 with a | ⟨a,b⟩
    · rw [a] at he
      exact (mism_self _ _ he).elim
    have l : val3 z ≤ e := by
      simp only [mism,digit,mem_singleton] at he
      rcases he with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact val3_mono.monotone a
      exact val3_mono.monotone b
    change 2*val3 z < 2*val3 x + 3*e
    have := val3_mono h.1
    omega
  no x y z h hz := by
    have lt := val3_mono.lt_iff_lt.mp (show val3 x < val3 z from hz)
    rw [u,pulled_mem, and_iff_right lt] at h
    obtain ⟨ne,h⟩ := not_or.mp h
    have n := val3_mono.injective.ne ne
    have a := val3_gap lt
    have p : 0 < val3 x := by unfold val3; positivity
    change ∃ e, mism {val3 (G.move z)} {val3 y} e ∧ 2*val3 x+3*e < 2*val3 z
    by_cases b : z ≤ G.move z
    · have t := val3_gap (lt_of_not_ge (fun l => h ⟨b,l⟩))
      exact ⟨val3 y,by simp [mism,n.symm],by omega⟩
    have t := val3_gap (lt_of_not_ge b)
    exact ⟨val3 (G.move z),by simp [mism,n],by omega⟩

theorem sweep_fits (m : ℕ) : Fits (digit m) (sweep m) :=
  digit_fits _ fun x y => (identity_pull x y).symm

theorem scramble_fits (i : Fin m) : Fits (digit m) (scramble i) :=
  digit_fits _ fun _ _ => rfl

end Wire

end
end EpsNets3D.Transversals.Switch
