module

public import EpsNetsAnalysis.Transversals.Shallow.Sample

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

/-- 边界上的点可以统一取入或统一舍弃。 -/
def Trace (A : I → Test d) (S : Finset I) :=
  ∃ x : Vec d, ∃ take : Bool, ∀ i, i ∈ S ↔ 0 < A i x ∨ (take = true ∧ A i x = 0)

omit [DecidableEq I] in
theorem margin (f : I → ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ i, f i ≠ 0 → r < |f i| := by
  let U := univ.filter fun i => f i ≠ 0
  by_cases b : U.Nonempty
  · obtain ⟨i,e,h⟩ := exists_min_image U (fun i => |f i|) b
    have p := abs_pos.mpr (mem_filter.mp e).2
    exact ⟨_,half_pos p,fun j m => (half_lt_self p).trans_le (h j (mem_filter.mpr ⟨mem_univ _,m⟩))⟩
  exact ⟨1,one_pos,fun i m => (b ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩).elim⟩

theorem Trace.strict {S : Finset I} (u : Trace A S) (c : Vec d) (p : ∀ i, A i c = 1) :
    Strict A S := by
  obtain ⟨x,b,h⟩ := u
  obtain ⟨r,q,f⟩ := margin fun i => A i x
  let t := if b then r else -r
  have a : -r ≤ t ∧ t ≤ r := by unfold t;split <;> constructor <;> linarith
  refine ⟨x+t • c,?_⟩
  intro i
  have eq : A i (x+t • c) = A i x + t := by rw [map_add,map_smul,p,smul_eq_mul,mul_one]
  rcases lt_trichotomy (A i x) 0 with e|e|e
  · have y := f i e.ne
    rw [abs_of_neg e] at y
    have m : i ∉ S := by rw [h];simp [e.ne,e.not_gt]
    simp only [sgn,ite_eq_right m,LinearMap.neg_apply,eq]
    linarith
  · cases b <;> simp [sgn,h,e,p,t,q]
  have y := f i e.ne'
  rw [abs_of_pos e] at y
  have m : i ∈ S := (h i).mpr (Or.inl e)
  rw [sgn,ite_eq_left m,eq]
  linarith

def row (v : Fin d → ℝ) : Test d :=
  LinearMap.proj 0 + ∑ j : Fin d, v j • LinearMap.proj j.succ

def param (b : ℝ) (w : Fin d → ℝ) : Vec d := Fin.cons b w

theorem row_apply (v w : Fin d → ℝ) (b : ℝ) :
    row v (param b w) = b + ∑ j, v j * w j := by
  simp [row,param,LinearMap.sum_apply]

theorem row_one (v : Fin d → ℝ) : row v (param 1 0) = 1 := by simp [row_apply]

def half (V : I → Fin d → ℝ) (w : Fin d → ℝ) (b : ℝ) (closed : Bool) :=
  univ.filter fun i => 0 < b + ∑ j, V i j * w j ∨
    (closed = true ∧ b + ∑ j, V i j * w j = 0)

theorem strict_half (V : I → Fin d → ℝ) (w : Fin d → ℝ) (b : ℝ) (closed : Bool) :
    Strict (row ∘ V) (half V w b closed) := by
  apply Trace.strict _ (param 1 0) (fun _ => row_one _)
  exact ⟨param b w,closed,fun i => by simp [half,row_apply]⟩

end
end EpsNets3D.Transversals.Shallow
