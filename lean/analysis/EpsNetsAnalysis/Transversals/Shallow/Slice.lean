module

public import EpsNetsAnalysis.Transversals.Shallow.Planes

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


variable {I : Type} {d : ℕ} [DecidableEq I] {A : I → Test d}
variable [Fintype I]

variable {U : Finset I} {F : Plane I}

omit [DecidableEq I] in
theorem positive_scale (A : I → Test d) {t : ℝ} (u : 0 < t) (x) :
    signPair A (t • x) = signPair A x := by
  apply Prod.ext
  · change zeros A _ = zeros A x
    ext i
    simp only [in_zeros,map_smul,smul_eq_mul,mul_eq_zero,u.ne',false_or]
  change plus A _ = plus A x
  ext i
  simp only [in_plus,map_smul,smul_eq_mul,mul_pos_iff_of_pos_left u]

theorem scale_from (h : Regular A univ) {x y : Vec d} (T : Finset I)
    (c : T.card = d) (fx : ∀ i ∈ T, A i x = 0) (fy : ∀ i ∈ T, A i y = 0)
    (k : I) (ne : A k x ≠ 0) : y = (A k y / A k x) • x := by
  have m : k ∉ T := fun a => ne (fx k a)
  apply sub_eq_zero.mp
  apply h.rigid (subset_univ (insert k T)) (by rw [card_insert_of_notMem m,c])
  intro i hi
  rw [map_sub,map_smul,smul_eq_mul]
  rcases mem_insert.mp hi with rfl|e
  · rw [div_mul_cancel₀ _ ne,sub_self]
  rw [fx i e,fy i e,mul_zero,sub_self]

def bal (A : I → Test d) (U : Finset I) : Test d := ∑ i ∈ U, -A i

def Slice (A : I → Test d) (U : Finset I) (x : Vec d) :=
  bal A U x = 1 ∧ ∀ i ∈ U, A i x ≤ 0

omit [DecidableEq I] in
theorem on_slice (r : Realized A F) (s : supports U F) (u : d < U.card) :
    ∃ x, Slice A U x ∧ F = signPair A x := by
  obtain ⟨c,x,_,rfl⟩ := r
  have le (i) (m : i ∈ U) : A i x ≤ 0 :=
    not_lt.mp fun b => disjoint_left.mp s.2 (in_plus.mpr b) m
  have ne : ¬ U ⊆ zeros A x := fun sub => u.not_ge ((card_le_card sub).trans c.le)
  obtain ⟨k,pk,nk⟩ := not_subset.mp ne
  have t : A k x < 0 := lt_of_le_of_ne (le k pk) (mt in_zeros.mpr nk)
  have p : 0 < bal A U x := by
    simp only [bal,LinearMap.sum_apply,LinearMap.neg_apply]
    exact sum_pos' (fun i m => neg_nonneg.mpr (le i m)) ⟨k,pk,neg_pos.mpr t⟩
  refine ⟨(bal A U x)⁻¹ • x,⟨?_,?_⟩,(positive_scale A (inv_pos.mpr p) _).symm⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ p.ne']
  intro i m
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr p.le) (le i m)

theorem tangent_zero (h : Regular A univ) (n : d < Fintype.card I) {x y : Vec d}
    (c : (zeros A x).card = d) (s : Slice A U x)
    (v : bal A U y = 0) (z : ∀ i ∈ zeros A x, A i y = 0) : y = 0 := by
  have nz : x ≠ 0 := by intro b;have e := s.1;rw [b,map_zero] at e;exact zero_ne_one e
  obtain ⟨k,ne⟩ := h.full n nz
  have e := scale_from h _ c (fun _ a => in_zeros.mp a) z k ne
  have a := congrArg (bal A U) e
  rw [v,map_smul,smul_eq_mul,s.1,mul_one] at a
  rw [e,←a,zero_smul]

end
end EpsNets3D.Transversals.Shallow
