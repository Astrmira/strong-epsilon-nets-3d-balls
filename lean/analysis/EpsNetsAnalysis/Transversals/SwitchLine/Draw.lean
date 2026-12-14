module

public import EpsNetsAnalysis.Transversals.Switch.Base
public import EpsNetsAnalysis.Transversals.FiniteLaw.Independence
public import EpsNetsAnalysis.Transversals.FiniteLaw.Count

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset


variable {A B C Ω Ω' : Type}

open Mark Prob
variable [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ω']
  {t r k : ℕ} {a b h p q ε η : ℝ} {w : Mark → ℝ}

variable [DecidableEq A] {m l u j i d : ℕ} {θ α v : ℝ}

structure Draw (A Ω : Type) [Fintype Ω] where
  dist : A → Law Ω
  color : A → Ω → Mark
  points : A → Ω → ℕ

namespace Draw

variable (X : Draw A Ω)

def inks (x : A → Ω) := fun i => X.color i (x i)
def scores (x : A → Ω) := fun i => X.points i (x i)
def joint := product X.dist
def greenP (i : A) := (X.dist i).pr fun z => X.color i z=green
def blankP (i : A) := (X.dist i).pr fun z => X.color i z=blank
def live (i : A) := (X.dist i).pr fun z => X.color i z ≠ red
def uniform (θ p : ℝ) := ∀ i,X.greenP i=θ*p ∧ X.blankP i=1-θ

def success (i : A) (t : ℕ) (z : Ω) := X.color i z=green ∧ t ≤ X.points i z

def tail (i : A) (t : ℕ) := (X.dist i).pr (fun z => t ≤ X.points i z)
def raw (i : A) (t : ℕ) := (X.dist i).pr (X.success i t) / X.greenP i

omit [Fintype A] [DecidableEq A] in
theorem nonbad (i : A) : X.live i=X.greenP i+X.blankP i := by
  unfold live greenP blankP Law.pr
  rw [←Law.avg_add]
  congr 1
  ext x
  cases e : X.color i x <;> norm_num [e]

omit [Fintype A] [DecidableEq A] in
theorem tail_pos (i : A) (t : ℕ) : 0 ≤ X.tail i t :=
  Law.pr_pos ..

omit [Fintype A] [DecidableEq A] in
theorem raw_pos (i : A) (t : ℕ) : 0 ≤ X.raw i t :=
  div_nonneg (Law.pr_pos ..) (Law.pr_pos ..)

omit [Fintype A] [DecidableEq A] in
theorem raw_le (i : A) (t : ℕ) : X.raw i t ≤ 1 := by
  by_cases h : 0 < X.greenP i
  · exact (div_le_one h).mpr (Law.pr_mono _ fun _ q => q.1)
  have l := le_antisymm (le_of_not_gt h) (show 0 ≤ X.greenP i from Law.pr_pos ..)
  simp [raw,l]

omit [Fintype A] [DecidableEq A] in
theorem tail_zero (i : A) : X.tail i 0=1 := by simp [tail,Law.pr]

omit [Fintype A] [DecidableEq A] in
theorem success_pr (i : A) (t : ℕ) (h : 0 < X.greenP i) :
    (X.dist i).pr (X.success i t)=X.greenP i*X.raw i t := by
  rw [raw,mul_div_cancel₀ _ h.ne']

theorem project (i : A) (g : Ω → Prop) :
    X.joint.pr (fun x => g (x i))=(X.dist i).pr g :=
  at_one X.dist i (fun z => if g z then 1 else 0)

end Draw

def light (θ p : ℝ) := θ*p+(1-θ)

omit [Fintype A] [DecidableEq A] in
theorem Draw.uniform.live_eq {X : Draw A Ω} (h : X.uniform θ p) (i : A) :
    X.live i=light θ p := by rw [X.nonbad,(h i).1,(h i).2,light]

end
end EpsNets3D.Transversals.Switch
