module

public import EpsNetsAnalysis.Transversals.Shallow.Signs
public import EpsNetsAnalysis.Transversals.Probability.Product

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq J]
  {m d : ℕ} {A : I → Test d}

abbrev Word (I : Type) (m : ℕ) := Fin m → I
abbrev Pair (I : Type) (m : ℕ) := Word I m × Word I m

def iid (m : ℕ) (P : Law I) := product fun _ : Fin m => P

def panel (x : J → I) (S : Finset I) : Finset J := univ.filter fun i => x i ∈ S
def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0
def mass (P : Law I) (S : Finset I) := ∑ i ∈ S, P.mass i

omit [Fintype I] [DecidableEq J] in
theorem panel_in {x : J → I} {S : Finset I} {i : J} :
    i ∈ panel x S ↔ x i ∈ S := by simp [panel]

omit [Fintype I] in
theorem panel_strict (x : J → I) {S : Finset I} (h : Strict A S) :
    Strict (A ∘ x) (panel x S) := by
  obtain ⟨v,p⟩ := h
  exact ⟨v,fun i => by simpa [sgn,panel_in] using p (x i)⟩

omit [Fintype I] [DecidableEq J] in
theorem panel_size (S : Finset I) (x : J → I) :
    ((panel x S).card:ℝ) = ∑ i, bit S (x i) := by
  unfold bit
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem bit_mass (P : Law I) (S : Finset I) : P.avg (bit S) = mass P S := by
  simp [Law.avg,bit,mass]

theorem panel_avg (P : Law I) (S : Finset I) (m : ℕ) :
    (iid m P).avg (fun x => ((panel x S).card:ℝ)) = m * mass P S := by
  have at_i (i : Fin m) : (iid m P).avg (fun x => bit S (x i)) = mass P S := by
    simpa only [prod_singleton,iid,bit_mass] using
      product_part (fun _ : Fin m => P) {i} (fun _ => bit S)
  simp_rw [panel_size]
  rw [Law.avg_sum (iid m P) univ (fun i x => bit S (x i))]
  simp [at_i]

omit [DecidableEq I] in
theorem jensen (P : Law I) (f : I → ℝ) :
    Real.exp (P.avg f) ≤ P.avg (fun x => Real.exp (f x)) := by
  let a := P.avg f
  have eq : P.avg (fun x => Real.exp a * (f x - a + 1)) = Real.exp a := by
    rw [Law.avg_mul,Law.avg_add,Law.avg_sub,Law.avg_const,Law.avg_const]
    simp [a]
  change Real.exp a ≤ _
  rw [←eq]
  apply Law.avg_le
  intro x
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x - a)) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,add_sub_cancel]

end
end EpsNets3D.Transversals.Shallow
