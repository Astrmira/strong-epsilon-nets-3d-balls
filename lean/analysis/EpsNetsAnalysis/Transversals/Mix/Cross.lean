module

public import EpsNetsAnalysis.Transversals.Mix.Guard

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Stage

variable {Ω' : Type} [Fintype Ω'] (G : Stage A Ω) (F : Stage B Ω') (X : Draw (A × B) Ψ)

/-- 下一块的第 i 列。列中不同位置取自不同且相互独立的前驱子表。 -/
def beside (i : A) : Draw B (Ω × (A → Ψ)) where
  dist b := (G.feed (X.along b)).dist i
  color b := (G.feed (X.along b)).color i
  points b := (G.feed (X.along b)).points i

omit [DecidableEq B] [Fintype B] in
theorem beside_mass (i : A) (b : B) (j : Mark) :
    ((G.beside X i).palette b).mass j =
      G.law.avg (fun x => (X.palette ((G.chip x).move.symm i,b)).mass j) :=
  G.feed_mass (X.along b) i j

theorem join_mass (i : A) (b : B) (j : Mark) :
    (((G.join F).feed X).palette (i,b)).mass j =
      ((F.feed (G.beside X i)).palette b).mass j := by
  rw [feed_mass,feed_mass]
  let P := product (fun _ : B => G.law)
  let Q := product (fun _ : A => F.law)
  let u (x : B → Ω) (y : Ω') :=
    let a := (F.chip y).move.symm b
    (X.palette ((G.chip (x a)).move.symm i,a)).mass j
  change (P.both Q).avg (fun z => u z.1 (z.2 i)) = _
  rw [Law.both_avg]
  have e (x : B → Ω) : Q.avg (fun y => u x (y i)) = F.law.avg (u x) :=
    at_one (fun _ => F.law) i (u x)
  simp_rw [e]
  rw [Law.avg_swap]
  apply congrArg F.law.avg
  ext y
  let a := (F.chip y).move.symm b
  change P.avg (fun x => (X.palette ((G.chip (x a)).move.symm i,a)).mass j) =
    ((G.beside X i).palette a).mass j
  rw [beside_mass]
  exact at_one (fun _ => G.law) a (fun z => (X.palette ((G.chip z).move.symm i,a)).mass j)

theorem join_drop :
    (G.join F).dropEnergy X =
      (∑ b,G.dropEnergy (X.along b)) + ∑ i,F.dropEnergy (G.beside X i) := by
  have start : X.energy = ∑ b,(X.along b).energy := by
    rw [Draw.energy,Fintype.sum_prod_type,sum_comm];rfl
  have step : ∑ b,(G.feed (X.along b)).energy = ∑ i,(G.beside X i).energy := by
    unfold Draw.energy
    rw [sum_comm];rfl
  have stop : ((G.join F).feed X).energy = ∑ i,(F.feed (G.beside X i)).energy := by
    rw [Draw.energy,Fintype.sum_prod_type]
    simp only [join_mass,Draw.energy]
  simp only [dropEnergy,sum_sub_distrib,start,stop,step]
  ring

theorem sum_promise (w : Mark → ℝ) :
    ∑ b,(X.along b).promise w=X.promise w := by
  simp only [Draw.promise_eq]
  rw [Fintype.sum_prod_type,sum_comm];rfl

theorem beside_promise (w : Mark → ℝ) :
    ∑ i,(G.beside X i).promise w=X.promise w := by
  rw [←sum_promise X w]
  simp only [Draw.promise_eq]
  rw [sum_comm]
  have u (b : B) (i : A) : ((G.beside X i).palette b).avg w =
      G.law.avg (fun x => ∑ j,(X.palette ((G.chip x).move.symm i,b)).mass j*w j) := by
    rw [Law.avg]
    simp only [beside_mass,←Law.avg_right,←Law.avg_sum]
  simp_rw [u]
  have t (x : Ω) (b : B) :
      (∑ i,∑ j,(X.palette ((G.chip x).move.symm i,b)).mass j*w j) =
        ∑ i,∑ j,((X.along b).palette i).mass j*w j :=
    Equiv.sum_comp (G.chip x).move.symm (fun i => ∑ j, (X.palette (i,b)).mass j*w j)
  apply sum_congr rfl
  intro b _
  rw [←Law.avg_sum]
  simp_rw [fun x => t x b,Law.avg_const]
  rfl

end Stage

end
end EpsNets3D.Transversals.Switch
