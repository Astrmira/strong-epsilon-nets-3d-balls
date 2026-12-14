module

public import EpsNetsAnalysis.Transversals.Shallow.Perturb

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

def sgn (A : I → Test d) (S : Finset I) (i : I) : Test d :=
  if i ∈ S then A i else -A i

def Strict (A : I → Test d) (S : Finset I) :=
  ∃ x, ∀ i, 0 < sgn A S i x

def zeros (A : I → Test d) (x : Vec d) := univ.filter (fun i => A i x = 0)
def plus (A : I → Test d) (x : Vec d) := univ.filter (fun i => 0 < A i x)

omit [DecidableEq I] in
theorem in_zeros {i : I} {x : Vec d} : i ∈ zeros A x ↔ A i x = 0 := by simp [zeros]
omit [DecidableEq I] in
theorem in_plus {i : I} {x : Vec d} : i ∈ plus A x ↔ 0 < A i x := by simp [plus]

theorem sgn_zeros (A : I → Test d) (S : Finset I) (x) :
    zeros (sgn A S) x = zeros A x := by
  ext i
  by_cases h : i ∈ S <;> simp [in_zeros,sgn,h]

theorem preserve (A : I → Test d) (H : Finset (Finset I)) (h : ∀ S ∈ H, Strict A S) :
    ∃ B : I → Test d, Regular B univ ∧ ∀ S ∈ H, Strict B S := by
  unfold Strict at h
  choose! x hx using h
  let P i := H.image (fun S => if i ∈ S then x S else -x S)
  obtain ⟨B,g,p,_⟩ := perturb A univ P
  refine ⟨B,g,?_⟩
  intro S m
  refine ⟨x S,fun i => ?_⟩
  have a := p i (mem_univ _) _ (mem_image_of_mem _ m)
  by_cases t : i ∈ S
  · simp only [ite_eq_left t] at a
    simpa [sgn,t] using a (by simpa [sgn,t] using hx S m i)
  simp only [ite_eq_right t,map_neg] at a
  simpa [sgn,t] using a (by simpa [sgn,t] using hx S m i)

omit [DecidableEq I] in
theorem Regular.few {A : I → Test d} (h : Regular A univ) {x} (ne : x ≠ 0) :
    (zeros A x).card ≤ d := by
  by_contra! u
  obtain ⟨S,_,s,c⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _) (show d+1 ≤ (zeros A x).card from u)
  exact ne (h.rigid (subset_univ _) c (fun _ m => in_zeros.mp (s m)))

omit [DecidableEq I] in
theorem Regular.full {A : I → Test d} (h : Regular A univ) (n : d < Fintype.card I)
    {x} (ne : x ≠ 0) : ∃ i, A i x ≠ 0 := by
  by_contra! u
  have z : zeros A x = univ := by ext;simp [in_zeros,u]
  exact n.not_ge (by simpa [z] using h.few ne)

omit [DecidableEq I] [Fintype I] in
theorem nonzero_side (A : I → Test d) (T : Finset I) (t : T.card ≤ d) (h : ∀ x, x ≠ 0 →
    ∃ i, A i x ≠ 0) : ∃ y : Vec d, (∀ j ∈ T, A j y = 0) ∧ ∃ i, A i y < 0 := by
  obtain ⟨y,u,z⟩ := free A t
  obtain ⟨i,e⟩ := h y u
  rcases e.lt_or_gt with g|g
  · exact ⟨y,z,i,g⟩
  exact ⟨-y,fun j m => by rw [map_neg,z _ m,neg_zero],i,by rw [map_neg];exact neg_lt_zero.mpr g⟩

end
end EpsNets3D.Transversals.Shallow
