module

public import EpsNetsAnalysis.Transversals.SwitchLine.Progress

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

theorem Window.both (W : Window m θ p) {Y : Draw (Fin m) Ω}
    (h : Y.uniform θ p) (s : ε ≤ θ*p) (e : 0 < ε) (b : ε ≤ 1) :
    0 < ε*light θ p^m ∧ ε*light θ p^m ≤ 1 ∧
    ε ≤ light θ p ∧ light θ p ≤ 1 := by
  let i : Fin m := ⟨W.M,W.fits⟩
  have c : 0 ≤ Y.blankP i := Law.pr_pos ..
  have d : ε ≤ light θ p := by rw [←h.live_eq i,Y.nonbad,(h i).1];linarith
  have l : light θ p ≤ 1 := by rw [←h.live_eq i];exact Law.pr_le ..
  have a := e.trans_le d
  exact ⟨by positivity,(mul_le_of_le_one_right e.le (pow_le_one₀ a.le l)).trans b,d,l⟩

def extendChip (G : Chip A) (m : ℕ) := chain (fun _ => G) (fun _ => sweep m)

theorem progress.succ {G : Chip A} (g : progress G m l) :
    progress (extendChip G m) m (l+1) := by
  intro p θ ε W e h a s Ω _ D r d
  let R := fun _ : Fin m => G
  have u := r.cross R
  have k (i : Fin m) := g W e h a s (D.along i) (r.along i) d
  have y := sum_le_sum (s:=univ) fun i _ => (k i).1
  have f := sum_le_sum (s:=univ) fun i _ => (k i).2
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,D.along_volume] at y
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,D.along_measured] at f
  have v := volume_start e s r d
  rw [Nat.succ_mul,←add_assoc,Fintype.card_prod,Fintype.card_fin]
  push_cast
  constructor
  · apply le_trans _ (step_volume D G W r e h a (d+l*m))
    rw [←W.total_rate]
    linarith only [y]
  rcases isEmpty_or_nonempty A with o|o
  · simp [measured]
  obtain ⟨c,j,k',b⟩ := W.both (u (Classical.choice o)) s e h
  apply le_trans _ (step_raw D G r (e.trans_le s) (e.le.trans k') b e W.full (d+l*m))
  apply step_measure c j
  · convert f using 1;ring
  linarith only [y,v]

def idle (A : Type) : Chip A where
  move := Equiv.refl _
  hit _ _ := ∅
  skips := by simp
  flow _ s := s
  stay := fun _ _ _ => le_rfl
  route := fun c s y => ⟨y,zero_clear _,by simp⟩

theorem progress_zero (A : Type) [Fintype A] [DecidableEq A] (m : ℕ) :
    progress (idle A) m 0 := by
  intro p θ ε W e h a s Ω _ X r d
  have l (i : A) (j : ℕ) : (X.after (idle A)).tail i j=X.tail i j :=
    X.project i (fun z => j ≤ X.points i z)
  have b (i : A) (j : ℕ) : (X.after (idle A)).raw i j=X.raw i j := by
    rw [Draw.raw,Draw.after_green]
    exact congrArg (fun z => z/X.greenP i) (X.project i (X.success i j))
  rcases isEmpty_or_nonempty A with o|o
  · simp [volume,measured]
  obtain ⟨i⟩ := o
  have t : 0 ≤ light θ p := by rw [←r.live_eq i];exact Law.pr_pos ..
  have u := W.rate_pos
  simp only [volume,measured,l,b,zero_mul,add_zero,Nat.cast_zero,mul_zero,le_refl,true_and]
  rw [zero_sub,mul_neg]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))

end
end EpsNets3D.Transversals.Switch
