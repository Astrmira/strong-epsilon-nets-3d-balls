module

public import EpsNetsAnalysis.Transversals.Mix.Common

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

open Mark Prob

variable {A B Ω Ψ I : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype Ψ]
  [DecidableEq A] [DecidableEq B] {m l k : ℕ} {ρ θ p ε δ γ T C : ℝ} {w : Mark → ℝ}

namespace Draw

variable (X : Draw A Ω)

/-- 每个地址上三色概率的平方和，再对地址求和。 -/
def energy := ∑ i,∑ j,((X.palette i).mass j)^2

omit [DecidableEq A] in
theorem energy_nonneg : 0 ≤ X.energy :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq A] in
theorem energy_le : X.energy ≤ (Fintype.card A:ℝ) := by
  have q (i : A) : ∑ j,((X.palette i).mass j)^2 ≤ 1 := by
    apply le_trans _ (X.palette i).total.le
    exact sum_le_sum fun j _ => by
      rw [sq];exact mul_le_of_le_one_right ((X.palette i).nonneg _) ((X.palette i).mass_le_one _)
  simpa [energy] using (sum_le_sum (s:=univ) fun i _ => q i)

end Draw

namespace Stage

variable (G : Stage A Ω) (X : Draw A Ψ)

/-- 每个输出地址的边缘律。只在下一层的输入来自不同子表时取乘积。 -/
def feed : Draw A (Ω × (A → Ψ)) where
  dist _ := G.law.both X.joint
  color i z := (G.chip z.1).paint (X.inks z.2) i
  points i z := (G.chip z.1).flow (X.inks z.2) (X.scores z.2) i

def source (i : A) (j : Mark) (x : Ω) :=
  (X.palette ((G.chip x).move.symm i)).mass j

theorem feed_mass (i : A) (j : Mark) :
    ((G.feed X).palette i).mass j = G.law.avg (G.source X i j) := by
  change (G.law.both X.joint).pr (fun z =>
    (G.chip z.1).paint (X.inks z.2) i=j)=_
  rw [Law.pr,Law.both_avg]
  apply congrArg G.law.avg
  ext x
  let y := (G.chip x).move.symm i
  change _ = (X.dist y).pr (fun u => X.color y u=j)
  rw [←X.project y (fun u => X.color y u=j),Law.pr]
  apply congrArg X.joint.avg
  ext v
  simp only [Chip.paint,Draw.inks,y]
  split <;> simp_all

def dropEnergy := X.energy - (G.feed X).energy

theorem drop_eq :
    G.dropEnergy X = ∑ i,∑ j,G.law.var (G.source X i j) := by
  simp only [dropEnergy,Draw.energy,G.feed_mass,Law.var_eq,sum_sub_distrib]
  congr 1
  have e (x : Ω) : (∑ i,∑ j,G.source X i j x^2) = X.energy :=
    Equiv.sum_comp (G.chip x).move.symm (fun i => ∑ j,((X.palette i).mass j)^2)
  simp only [←Law.avg_sum,e,Law.avg_const]
  rfl

theorem drop_nonneg : 0 ≤ G.dropEnergy X := by
  rw [drop_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (sq_nonneg _)

theorem drop_one (i : A) (j : Mark) (x : Ω) :
    G.law.mass x * (G.source X i j x - ((G.feed X).palette i).mass j)^2 ≤ G.dropEnergy X := by
  rw [drop_eq,feed_mass]
  have v (a : A) (b : Mark) : 0 ≤ G.law.var (G.source X a b) :=
    sum_nonneg fun _ _ => mul_nonneg (Law.nonneg ..) (sq_nonneg _)
  apply le_trans _ (single_le_sum (f:=fun a => ∑ b,G.law.var (G.source X a b))
    (fun a _ => sum_nonneg fun b _ => v a b) (mem_univ i))
  apply le_trans _ (single_le_sum (f:=fun b => G.law.var (G.source X i b))
    (fun b _ => v i b) (mem_univ j))
  exact single_le_sum (f:=fun z => G.law.mass z *
    (G.source X i j z - G.law.avg (G.source X i j))^2)
    (fun _ _ => mul_nonneg (Law.nonneg ..) (sq_nonneg _)) (mem_univ x)

/-- 存在一个所有起点均可以正概率到达的共同终点。 -/
def Star (a : ℝ) := ∃ i,∀ y,∃ x,a ≤ G.law.mass x ∧ (G.chip x).move y=i

theorem near_or_drop {a : ℝ} (g : G.Star a) (ha : 0 < a) (d : 0 < γ) :
    (∃ Z,X.Near Z γ) ∨ a*γ^2 ≤ G.dropEnergy X := by
  obtain ⟨i,w⟩ := g
  by_cases h : X.Near ((G.feed X).palette i) γ
  · exact Or.inl ⟨_,h⟩
  right
  unfold Draw.Near at h
  push Not at h
  obtain ⟨y,j,u⟩ := h
  obtain ⟨x,t,e⟩ := w y
  have r := G.drop_one X i j x
  rw [source, (G.chip x).move.symm_apply_eq.mpr e.symm] at r
  exact le_trans (mul_le_mul t (by nlinarith) (sq_nonneg _) (ha.le.trans t)) r

end Stage

end
end EpsNets3D.Transversals.Switch
