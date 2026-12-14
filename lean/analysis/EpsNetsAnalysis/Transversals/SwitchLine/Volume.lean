module

public import EpsNetsAnalysis.Transversals.SwitchLine.Window
public import EpsNetsAnalysis.Transversals.SwitchLine.Recovery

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

variable {X : Draw A Ω}

variable {Y : Draw (Fin m) Ω} {z y : Fin m}

theorem slide {f : ℕ → ℝ} (v : ∀ i,0 ≤ f i) (l : f 0=1) (a : k ≤ m) (d : ℕ) :
    (k:ℝ)+(∑ i ∈ range d,f (i+1)) ≤ ∑ i ∈ range (d+m),f (i+1-k) := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : k+d ≤ d+m)) (fun _ _ _ => v _))
  rw [sum_range_add]
  have g : (∑ i ∈ range k,f (i+1-k)) = k := by
    rw [sum_congr rfl (g:=fun _ => 1) (fun i h => by
      rw [Nat.sub_eq_zero_of_le (mem_range.mp h)];exact l)]
    simp
  rw [g]
  exact add_le_add le_rfl (sum_le_sum fun i _ => by rw [show k+i+1-k=i+1 by omega])

def volume (X : Draw A Ω) (ε : ℝ) (d : ℕ) :=
  ∑ i,∑ j ∈ range d,trim ε (X.tail i (j+1))

def measured (X : Draw A Ω) (d : ℕ) := ∑ i,∑ j ∈ range d,X.raw i (j+1)

theorem volume_start (e : 0 < ε) (s : ε ≤ θ*p) (r : X.uniform θ p) (d : ℕ) :
    measured X d ≤ volume X ε d :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => trim_start s e r i _

theorem recover_sum (r : Y.uniform θ p) (s : 0 < θ*p) (v : 0 ≤ light θ p)
    (b : light θ p ≤ 1) (e : 0 < ε) (n : 1 < m) (d : ℕ) :
    measured Y d + ε*light θ p^m * (volume Y ε d - measured Y d) ≤
      measured (Y.after (sweep m)) (d+m) := by
  let f := turn n
  have g := sum_le_sum (s:=univ) (fun y _ => sum_le_sum (s:=range d)
    (fun j _ => recover_trim r s (turn_diff (by decide : 0 < 1) n y) v b e (j+1)))
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at g
  have u := Equiv.sum_comp f (fun y => ∑ j ∈ range d,trim ε (Y.tail y (j+1)))
  rw [u] at g
  exact g.trans (sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right ..)) (fun _ _ _ => Draw.raw_pos ..))

end
end EpsNets3D.Transversals.Switch
