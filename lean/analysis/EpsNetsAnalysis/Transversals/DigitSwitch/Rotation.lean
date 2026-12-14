module

public import EpsNetsAnalysis.Transversals.DigitSwitch.Identity

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


open Mark
variable {m : ℕ} {x y j i z : Fin m}

variable {l : ℕ}

def retreat (h : l < m) (y : Fin m) : Fin m :=
  ⟨if l ≤ y.val then y.val-l else y.val+m-l,by split <;> omega⟩

def advance (h : l < m) (y : Fin m) : Fin m :=
  ⟨if y.val+l < m then y.val+l else y.val+l-m,by split <;> omega⟩

def turn (h : l < m) : Fin m ≃ Fin m where
  toFun := retreat h
  invFun := advance h
  left_inv := by intro u;ext;simp only [advance,retreat];split_ifs <;> omega
  right_inv := by intro u;ext;simp only [advance,retreat];split_ifs <;> omega

theorem turn_diff (g : 0 < l) (h : l < m) (y : Fin m) : turn h y ≠ y := by
  intro e
  have u := congrArg Fin.val e
  change (retreat h y).val=y.val at u
  simp only [retreat] at u
  split_ifs at u <;> omega

theorem turn_inj {k : ℕ} (h : l < m) (b : k < m) (y : Fin m) (e : turn h y=turn b y) : l=k := by
  have u : (retreat h y).val=(retreat b y).val := congrArg Fin.val e
  simp only [retreat] at u
  split_ifs at u <;> omega

theorem count_forward (h : l < m) (y : Fin m) (a : l ≤ y.val) :
    (Ioc (turn h y) y).card = l := by
  rw [Fin.card_Ioc]
  change y.val-(retreat h y).val=l
  simp [retreat,a];omega

theorem wrap_empty (h : l < m) (y : Fin m) (a : y.val < l) :
    Ioc (turn h y) y=∅ := by
  apply Ioc_eq_empty_of_le
  change y.val ≤ (retreat h y).val
  simp [retreat,a.not_ge];omega

theorem count_ahead (h : l < m) :
    (univ.filter (fun y : Fin m => l ≤ y.val)).card = m-l := by
  rw [show (univ.filter (fun y : Fin m => l ≤ y.val)) = Ici (⟨l,h⟩:Fin m) by
    ext;simp [Fin.le_def],Fin.card_Ici]

end
end EpsNets3D.Transversals.Switch
