module

public import EpsNetsAnalysis.Transversals.Shallow.Half

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

def coord (a : Test d) : Vec d := fun j => a (Pi.single j 1)
def dual (x : Vec d) : Test d := ∑ j, x j • LinearMap.proj j

theorem expand (x : Vec d) : (∑ j, x j • (Pi.single j 1 : Vec d)) = x := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem dual_pair (x : Vec d) (a : Test d) : dual x (coord a) = a x := by
  have e := congrArg a (expand x)
  simpa only [dual,coord,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    map_sum,map_smul] using e

theorem coord_pair (a b : Test d) : a (coord b) = b (coord a) := by
  rw [←dual_pair,←dual_pair (coord a) b]
  simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem coord_nonzero {a : Test d} (ne : a ≠ 0) : coord a ≠ 0 := by
  intro z
  apply ne
  apply LinearMap.ext
  intro x
  rw [←dual_pair,z,map_zero]
  rfl

theorem avoid_test (x : Vec d) (P T : Finset (Test d)) :
    ∃ y, (∀ a ∈ P, 0 < a x → 0 < a y) ∧ ∀ a ∈ T, a ≠ 0 → a y ≠ 0 := by
  obtain ⟨b,h,f⟩ := avoid (dual x) (P.image coord) (T.image coord)
  refine ⟨coord b,?_,?_⟩
  · intro a e v
    rw [coord_pair]
    exact h _ (mem_image_of_mem _ e) (by rw [dual_pair];exact v)
  intro a e v
  rw [coord_pair]
  exact f _ (mem_image_of_mem _ e) (coord_nonzero v)

theorem distinct_scores (h : Regular A univ) (D : 0 < d) {c : Vec d} (p : ∀ i, 0 < A i c)
    {S} (r : Strict A S) :
    ∃ y, (∀ i, 0 < sgn A S i y) ∧ Function.Injective (fun i => A i y / A i c) := by
  obtain ⟨x,hx⟩ := r
  let diff (t : I × I) : Test d := A t.2 c • A t.1 - A t.1 c • A t.2
  obtain ⟨y,g,f⟩ := avoid_test x (univ.image (sgn A S)) (univ.image diff)
  refine ⟨y,fun i => g _ (mem_image_of_mem _ (mem_univ i)) (hx _),?_⟩
  intro i j eq
  by_contra ne
  obtain ⟨v,u⟩ := h {i,j} (subset_univ _) (by rw [card_pair ne];omega)
    (fun k => if k = i then 1 else 0)
  have a : diff (i,j) ≠ 0 := by
    intro z
    have s := congrArg (fun l : Test d => l v) z
    simp [diff,u i (by simp),u j (by simp),Ne.symm ne,(p j).ne'] at s
  have e := f _ (mem_image_of_mem _ (mem_univ (i,j))) a
  apply e
  have m := (div_eq_div_iff (p i).ne' (p j).ne').mp eq
  simp only [diff,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith

end
end EpsNets3D.Transversals.Shallow
