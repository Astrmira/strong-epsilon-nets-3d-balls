module

public import EpsNetsAnalysis.Transversals.Switch.Base

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark
variable (G : B → Chip A) (F : A → Chip B)
  (c : A × B → Mark) (s : A × B → ℕ)

def row (z : A × B → C) (b : B) : A → C := fun i => z (i,b)
def col (z : A × B → C) (a : A) : B → C := fun j => z (a,j)

def first (G : B → Chip A) : A × B ≃ A × B where
  toFun v := ((G v.2).move v.1,v.2)
  invFun v := ((G v.2).move.symm v.1,v.2)
  left_inv := by intro;simp
  right_inv := by intro;simp

def second (F : A → Chip B) : A × B ≃ A × B where
  toFun v := (v.1,(F v.1).move v.2)
  invFun v := (v.1,(F v.1).move.symm v.2)
  left_inv := by intro;simp
  right_inv := by intro;simp

def mid (G : B → Chip A) (c : A × B → Mark) (a : A) (b : B) :=
  (G b).paint (row c b) a

def step (G : B → Chip A) (c : A × B → Mark) (s : A × B → ℕ) (a : A) (b : B) :=
  (G b).flow (row c b) (row s b) a

def back (G : B → Chip A) (a : A) (b : B) := ((G b).move.symm a,b)

theorem back_inj (a : A) : Function.Injective (back G a) :=
  fun _ _ h => congrArg Prod.snd h

def horizontal (G : B → Chip A) (x y : A × B) :=
  ((G x.2).hit x.1 y.1).image (fun a => (a,x.2))

def vertical (G : B → Chip A) (F : A → Chip B) (x y : A × B) :=
  ((F y.1).hit x.2 y.2).image (back G y.1)

theorem horizontal_not (x y : A × B) : x ∉ horizontal G x y := by
  rintro u
  obtain ⟨a,g,e⟩ := mem_image.mp u
  have : a=x.1 := congrArg Prod.fst e
  exact (G x.2).skips _ y.1 (this ▸ g)

theorem vertical_not (x y z : A × B) (g : z.2=x.2) : z ∉ vertical G F x y := by
  rintro u
  obtain ⟨b,h,e⟩ := mem_image.mp u
  have t : b=x.2 := (show b=z.2 from congrArg Prod.snd e).trans g
  exact (F y.1).skips _ y.2 (t ▸ h)

theorem perpendicular (x y : A × B) : Disjoint (horizontal G x y) (vertical G F x y) := by
  apply disjoint_left.mpr
  intro z g h
  obtain ⟨a,_,rfl⟩ := mem_image.mp g
  exact vertical_not G F x y (a,x.2) rfl h

def chain (G : B → Chip A) (F : A → Chip B) : Chip (A × B) where
  move := (first G).trans (second F)
  hit x y := horizontal G x y ∪ vertical G F x y
  skips := fun x y e => (mem_union.mp e).elim (horizontal_not G x y) (vertical_not G F x y x rfl)
  flow c s y := (F y.1).flow (mid G c y.1) (step G c s y.1) y.2
  stay := by
    intro c s v
    exact ((G v.2).stay (row c v.2) (row s v.2) v.1).trans
      ((F _).stay (mid G c _) (step G c s _) v.2)
  route := by
    intro c s y
    obtain ⟨b,r,u⟩ := (F y.1).route (mid G c y.1) (step G c s y.1) y.2
    obtain ⟨a,t,v⟩ := (G b).route (row c b) (row s b) y.1
    refine ⟨(a,b),Clear.union ((clear_image c (fun i => (i,b)) _).mpr t)
      ((clear_image c (back G y.1) _).mpr r),?_⟩
    rw [gain_union (perpendicular ..),horizontal,vertical,
      gain_image c (fun i j e => congrArg Prod.fst e),gain_image c (back_inj ..),←add_assoc]
    exact u.trans (Nat.add_le_add_right v _)

end
end EpsNets3D.Transversals.Switch
