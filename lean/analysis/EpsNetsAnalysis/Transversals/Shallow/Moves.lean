module

public import EpsNetsAnalysis.Transversals.Shallow.Slice

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

variable {U : Finset I} {x y : Vec d} {w : I → Vec d}

def Moves (A : I → Test d) (U : Finset I) (x : Vec d) (w : I → Vec d) :=
  ∀ i ∈ zeros A x, bal A U (w i) = 0 ∧ (∀ j ∈ zeros A x, A j (w i) = if i = j then -1 else 0)

theorem moves (h : Regular A univ) (s : Slice A U x) (c : (zeros A x).card = d) :
    ∃ w, Moves A U x w := by
  have each (i : I) := h (zeros A x) (subset_univ _) (by omega)
    (fun j => if i = j then -1 else 0)
  choose v hv using each
  refine ⟨fun i => v i - bal A U (v i) • x,?_⟩
  intro i _
  constructor
  · rw [map_sub,map_smul,smul_eq_mul,s.1,mul_one,sub_self]
  intro j m
  rw [map_sub,map_smul,in_zeros.mp m,smul_zero,sub_zero,hv i j m]

theorem Moves.ne (m : Moves A U x w) {i} (u : i ∈ zeros A x) : w i ≠ 0 := by
  intro e
  have b := (m i u).2 i u
  rw [e,map_zero,ite_eq_left rfl] at b
  norm_num at b

theorem decompose (h : Regular A univ) (n : d < Fintype.card I)
    (s : Slice A U x) (c : (zeros A x).card = d) (m : Moves A U x w)
    (t : Slice A U y) :
    y - x = ∑ i ∈ zeros A x, (-A i y) • w i := by
  apply sub_eq_zero.mp
  apply tangent_zero h n c s
  · rw [map_sub,map_sub,t.1,s.1,sub_self,map_sum]
    have z : (∑ i ∈ zeros A x, bal A U ((-A i y) • w i)) = 0 :=
      sum_eq_zero fun i a => by rw [map_smul,(m _ a).1,smul_zero]
    rw [z,sub_zero]
  intro j b
  rw [map_sub,map_sub,in_zeros.mp b,sub_zero,map_sum,sum_eq_single_of_mem j b]
  · rw [map_smul,smul_eq_mul,(m _ b).2 _ b,ite_eq_left rfl]
    ring
  intro i a e
  rw [map_smul,(m _ a).2 _ b,ite_eq_right e,smul_zero]

theorem exposed (h : Regular A univ) (n : d < Fintype.card I) (g : Test d)
    (s : Slice A U x) (c : (zeros A x).card = d) (m : Moves A U x w)
    (sub : zeros A x ⊆ U) (nz : ∀ i ∈ zeros A x, g (w i) ≠ 0)
    (t : Slice A U y) (neq : x ≠ y)
    (hold : ∀ i ∈ zeros A x, g (w i) < 0 → A i y = 0) :
    g x < g y := by
  have ee : ∃ i ∈ zeros A x, A i y < 0 := by
    by_contra! b
    have e := decompose h n s c m t
    have z : ∀ i ∈ zeros A x, A i y = 0 :=
      fun i a => le_antisymm (t.2 i (sub a)) (b i a)
    rw [sum_eq_zero (fun i a => by rw [z i a,neg_zero,zero_smul])] at e
    exact neq (sub_eq_zero.mp e).symm
  have pos (i) (a : i ∈ zeros A x) (lt : A i y < 0) : 0 < g ((-A i y) • w i) := by
    rw [map_smul,smul_eq_mul]
    have p := (nz i a).lt_or_gt.resolve_left (fun b => lt.ne (hold i a b))
    exact mul_pos (neg_pos.mpr lt) p
  rw [←sub_pos,←map_sub,decompose h n s c m t,map_sum]
  apply sum_pos'
  · intro i a
    rcases (t.2 i (sub a)).eq_or_lt with e|u
    · rw [e,neg_zero,zero_smul,map_zero]
    exact (pos i a u).le
  obtain ⟨i,a,u⟩ := ee
  exact ⟨i,a,pos i a u⟩

end
end EpsNets3D.Transversals.Shallow
