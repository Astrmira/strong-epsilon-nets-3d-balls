module

public import EpsNetsAnalysis.Transversals.Switch.Guarantee
public import EpsNetsAnalysis.Transversals.SwitchLine.Layers
public import EpsNetsAnalysis.Transversals.FiniteLaw.Domination

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

theorem sum_marks (f : Mark → ℝ) : (∑ i,f i)=f green + f red + f blank := by
  change (∑ i ∈ ({green,red,blank}:Finset Mark),f i)=_
  simp;ring

theorem total_marks (Q : Law Mark) : Q.mass green + Q.mass red + Q.mass blank = 1 :=
  (sum_marks Q.mass).symm.trans Q.total

def active (z : A → Bool) : ℝ := ∑ i,obs (z i)

omit [DecidableEq A] in
theorem active_eq (c : A → Mark) :
    active (holds c)=(Fintype.card A:ℝ)-∑ i,if c i=blank then (1:ℝ) else 0 := by
  have u (i : A) : obs (holds c i)=1-(if c i=blank then (1:ℝ) else 0) := by
    cases h : c i <;> simp [obs,holds,h]
  simp only [active,u,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

namespace Draw

variable (X : Draw A Ω)

def palette (i : A) := (X.dist i).imageLaw (X.color i)
def promise (w : Mark → ℝ) := X.joint.avg (fun x => reward (X.inks x) w)
def population := X.joint.avg (fun x => active (holds (X.inks x)))
def income (G : Chip A) := X.joint.avg (fun x => G.earned (X.inks x) (X.scores x))

theorem promise_eq (w : Mark → ℝ) : X.promise w = ∑ i,(X.palette i).avg w := by
  rw [promise]
  simp only [reward, Law.avg_sum]
  exact sum_congr rfl fun i _ => (at_one X.dist i (fun z => w (X.color i z))).trans
    (Law.image_avg ..).symm

theorem population_eq :
    X.population=(Fintype.card A:ℝ)-∑ i,(X.palette i).mass blank := by
  simp only [population,active_eq,Law.avg_sub, Law.avg_const,Law.avg_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←pr_avg]
  exact X.project i (fun z => X.color i z=blank)

theorem promise_le (h : ∀ j,w j ≤ C) : X.promise w ≤ Fintype.card A*C := by
  apply Law.avg_mono
  intro x
  simpa [reward] using sum_le_sum (s:=univ) (fun i _ => h (X.inks x i))

theorem income_nonneg (G : Chip A) : 0 ≤ X.income G :=
  sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (Chip.earned_pos ..)

omit [Fintype A] [DecidableEq A] in
theorem fixed_color {Q : Law Mark} (v : ∀ i,X.palette i=Q) {θ p : ℝ}
    (g : Q.mass green=θ*p) (b : Q.mass blank=1-θ) :
    X.uniform θ p := by
  intro i
  change (X.palette i).mass green=_ ∧ (X.palette i).mass blank=_
  rw [v];exact ⟨g,b⟩

theorem promise_uniform (u : X.uniform θ p) (w : Mark → ℝ) :
    X.promise w = (Fintype.card A:ℝ)*rewardMean θ p w := by
  have e (i : A) : (X.palette i).avg w=rewardMean θ p w := by
    have g : (X.palette i).mass green=θ*p := (u i).1
    have b : (X.palette i).mass blank=1-θ := (u i).2
    have r : (X.palette i).mass red=θ*(1-p) := by linarith [total_marks (X.palette i)]
    rw [Law.avg,sum_marks,g,b,r,rewardMean]
  simp only [promise_eq,e,sum_const,card_univ,nsmul_eq_mul]

theorem population_uniform (u : X.uniform θ p) :
    X.population=(Fintype.card A:ℝ)*θ := by
  have b (i : A) : (X.palette i).mass blank=1-θ := (u i).2
  rw [population_eq]
  simp only [b,sum_const,card_univ,nsmul_eq_mul];ring

end Draw

end
end EpsNets3D.Transversals.Switch
