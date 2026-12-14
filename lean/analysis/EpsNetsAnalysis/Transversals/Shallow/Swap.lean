module

public import EpsNetsAnalysis.Transversals.Shallow.Sample

@[expose] public section

namespace EpsNets3D.Transversals.Shallow
noncomputable section
open scoped Classical
open Finset


open Prob

variable {I : Type} [DecidableEq I] [Fintype I] {m d : ℕ} {A : I → Test d}

def pool (z : Pair I m) (i : Bool × Fin m) := if i.1 then z.2 i.2 else z.1 i.2

def swap (b : Fin m → Bool) (z : Pair I m) : Pair I m :=
  (fun i => pool z (b i,i),fun i => pool z (!(b i),i))

omit [DecidableEq I] [Fintype I] in
theorem swap_twice (b : Fin m → Bool) (z : Pair I m) : swap b (swap b z) = z := by
  apply Prod.ext <;> funext i <;> cases e : b i <;> simp [swap,pool,e]

def coin (m : ℕ) := product fun _ : Fin m => bern (1/2) (by norm_num)

def both (P : Law I) (m : ℕ) : Law (Pair I m) where
  mass z := (iid m P).mass z.1 * (iid m P).mass z.2
  nonneg z := mul_nonneg ((iid m P).nonneg _) ((iid m P).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

omit [DecidableEq I] in
theorem both_avg (P : Law I) (m : ℕ) (f : Pair I m → ℝ) :
    (both P m).avg f = (iid m P).avg (fun x => (iid m P).avg (fun y => f (x,y))) := by
  unfold Law.avg both
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

omit [DecidableEq I] in
theorem swap_mass (P : Law I) (b : Fin m → Bool) (z : Pair I m) :
    (both P m).mass (swap b z) = (both P m).mass z := by
  simp only [both,iid,product,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e : b i <;> simp [pool,swap,e,mul_comm]

omit [DecidableEq I] in
theorem symmetrize (P : Law I) (f : Pair I m → ℝ) :
    (both P m).avg f = (both P m).avg (fun z => (coin m).avg (fun b => f (swap b z))) := by
  have e (b : Fin m → Bool) :
      (both P m).avg (fun z => f (swap b z)) = (both P m).avg f := by
    let s : Equiv.Perm (Pair I m) := ⟨swap b,swap b,swap_twice b,swap_twice b⟩
    apply Eq.trans _ (Equiv.sum_comp s (fun z => (both P m).mass z * f z))
    exact sum_congr rfl fun z _ => congrArg (· * f (swap b z)) (swap_mass P b z).symm
  have eq : (coin m).avg (fun b => (both P m).avg (fun z => f (swap b z))) =
      (both P m).avg f := by simp_rw [e];rw [Law.avg_const]
  apply eq.symm.trans
  simp only [Law.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end EpsNets3D.Transversals.Shallow
