module

public import EpsNetsAnalysis.Transversals.Probability.Product

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

inductive Mark where
  | green
  | red
  | blank
  deriving DecidableEq

open Mark

instance : Fintype Mark := ⟨{green,red,blank},by intro i;cases i <;> simp⟩

def Clear (c : A → Mark) (S : Finset A) := ∀ i ∈ S,c i ≠ red
def gain (c : A → Mark) (S : Finset A) : ℕ := (S.filter fun i => c i=green).card

@[simp] theorem zero_clear (c : A → Mark) : Clear c ∅ := by simp [Clear]
@[simp] theorem zero_gain (c : A → Mark) : gain c ∅ = 0 := by simp [gain]

theorem Clear.union [DecidableEq A] {c : A → Mark} {S T : Finset A} (s : Clear c S) (t : Clear c T) :
    Clear c (S∪T) := by
  intro i h
  exact (mem_union.mp h).elim (s i) (t i)

theorem gain_union [DecidableEq A] {c : A → Mark} {S T : Finset A} (h : Disjoint S T) :
    gain c (S∪T) = gain c S+gain c T := by
  rw [gain,filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]
  rfl

theorem clear_image [DecidableEq B] (c : B → Mark) (f : A → B) (S : Finset A) :
    Clear c (S.image f) ↔ Clear (fun i => c (f i)) S := by
  simp [Clear]

theorem gain_image [DecidableEq B] (c : B → Mark) {f : A → B} (h : Function.Injective f) (S : Finset A) :
    gain c (S.image f) = gain (fun i => c (f i)) S := by
  rw [gain,filter_image,card_image_of_injective _ h]
  rfl

/-- 每个输出地址有一条避开所有红标号的路径，实现所给分数。 -/
structure Chip (A : Type) where
  move : A ≃ A
  hit : A → A → Finset A
  skips : ∀ a y,a ∉ hit a y
  flow : (A → Mark) → (A → ℕ) → A → ℕ
  stay : ∀ c s i,s i ≤ flow c s (move i)
  route : ∀ c s y,∃ a,Clear c (hit a y) ∧ flow c s y ≤ s a + gain c (hit a y)

namespace Chip

def paint (G : Chip A) (c : A → Mark) : A → Mark := fun y => c (G.move.symm y)
@[simp] theorem paint_move (G : Chip A) (c : A → Mark) (i : A) :
    G.paint c (G.move i) = c i := by simp [paint]

def Bounded (G : Chip A) (m : ℕ) := ∀ i j,(G.hit i j).card ≤ m

def plus (G : Chip A) (c : A → Mark) (s : A → ℕ) (i : A) :=
  (G.flow c s (G.move i):ℝ)-s i

theorem nonneg (G : Chip A) (c : A → Mark) (s : A → ℕ) (i : A) :
    0 ≤ G.plus c s i := sub_nonneg.mpr (Nat.cast_le.mpr (G.stay c s i))

def earned [Fintype A] (G : Chip A) (c : A → Mark) (s : A → ℕ) :=
  ∑ i, if c i=green then G.plus c s i else 0

theorem earned_pos [Fintype A] (G : Chip A) (c : A → Mark) (s : A → ℕ) :
    0 ≤ G.earned c s := sum_nonneg fun i _ => by split;exact G.nonneg ..;exact le_rfl

end Chip

end
end EpsNets3D.Transversals.Switch
