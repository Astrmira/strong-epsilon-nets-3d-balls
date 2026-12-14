module

public import EpsNetsAnalysis.Transversals.Switch.Base

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


open Mark
variable {m : ℕ} {x y j i z : Fin m}

def placeLast (j z : Fin m) : Fin m :=
  ⟨if z=j then m-1 else if j<z then z.val-1 else z.val, by split_ifs <;> omega⟩

theorem last_inj (j : Fin m) : Function.Injective (placeLast j) := by
  intro i k h
  have e := congrArg Fin.val h
  simp only [placeLast] at e
  split_ifs at e <;> omega

def suffix (j : Fin m) : Fin m ≃ Fin m :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (last_inj j))

def takes (π : Fin m ≃ Fin m) (x y z : Fin m) :=
  x<z ∧ (π z=y ∨ (z ≤ π z ∧ z ≤ y))

def pulled (π : Fin m ≃ Fin m) (x y : Fin m) :=
  univ.filter (takes π x y)

@[simp] theorem pulled_mem {π : Fin m ≃ Fin m} :
    z ∈ pulled π x y ↔ x<z ∧ (π z=y ∨ (z ≤ π z ∧ z ≤ y)) := by simp [pulled,takes]

@[simp] theorem empty_follow (j x : Fin m) : pulled (suffix j) x (suffix j x) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z u
  obtain ⟨h,e|⟨a,b⟩⟩ := pulled_mem.mp u
  · exact h.ne ((suffix j).injective e.symm)
  change z ≤ placeLast j z at a
  change z ≤ placeLast j x at b
  simp only [Fin.le_def,placeLast] at a b
  split_ifs at a b <;> omega

@[simp] theorem identity_pull (x y : Fin m) :
    pulled (Equiv.refl _) x y=Ioc x y := by
  ext z
  simp only [pulled_mem,Equiv.refl_apply,le_refl,true_and,mem_Ioc]
  exact and_congr_right fun _ => or_iff_right_of_imp (fun h => h.le)

def scramble (j : Fin m) : Chip (Fin m) where
  move := suffix j
  hit := pulled (suffix j)
  skips := fun x _ u => lt_irrefl x (pulled_mem.mp u).1
  flow _ s y := s ((suffix j).symm y)
  stay := by intro c s i;simp
  route := by
    intro c s y
    obtain ⟨i,rfl⟩ := (suffix j).surjective y
    exact ⟨i,by simp,by simp⟩

theorem scramble_star (j : Fin m) : (scramble j).move j=⟨m-1,by have := j.isLt;omega⟩ := by
  apply Fin.ext
  change (placeLast j j).val=m-1
  simp [placeLast]

end
end EpsNets3D.Transversals.Switch
