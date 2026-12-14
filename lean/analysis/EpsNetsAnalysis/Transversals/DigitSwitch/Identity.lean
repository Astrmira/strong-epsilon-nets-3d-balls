module

public import EpsNetsAnalysis.Transversals.DigitSwitch.Last

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


open Mark
variable {m : ℕ} {x y j i z : Fin m}

def options (c : Fin m → Mark) (s : Fin m → ℕ) (y i : Fin m) :=
    if Clear c (Ioc i y) then s i+gain c (Ioc i y) else 0

theorem opt_self (c : Fin m → Mark) (s : Fin m → ℕ) (y : Fin m) :
    options c s y y=s y := by simp [options]

def extendScore (c : Fin m → Mark) (s : Fin m → ℕ) (y : Fin m) :=
  univ.sup (options c s y)

theorem stay_score (c : Fin m → Mark) (s : Fin m → ℕ) (y : Fin m) :
    s y ≤ extendScore c s y :=
  (opt_self c s y).symm.le.trans (le_sup (f:=options c s y) (mem_univ _))

theorem interval_score {c : Fin m → Mark} (s : Fin m → ℕ) (h : Clear c (Ioc i y)) :
    s i + gain c (Ioc i y) ≤ extendScore c s y := by
  have u := le_sup (f:=options c s y) (mem_univ i)
  rw [options,ite_eq_left h] at u
  exact u

/-- 区间不含前驱，向下走时区间为空。只检查实际收集的标号。 -/
def sweep (m : ℕ) : Chip (Fin m) where
  move := Equiv.refl _
  hit := Ioc
  skips := by simp
  flow := extendScore
  stay := stay_score
  route := by
    intro c s y
    obtain ⟨i,_,l⟩ := exists_mem_eq_sup univ ⟨y,mem_univ _⟩ (options c s y)
    rw [extendScore,l,options]
    split
    next h => exact ⟨_,h,le_rfl⟩
    exact ⟨y,by simp,by omega⟩

end
end EpsNets3D.Transversals.Switch
