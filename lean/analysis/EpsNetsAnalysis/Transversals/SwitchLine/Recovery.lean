module

public import EpsNetsAnalysis.Transversals.SwitchLine.After
public import EpsNetsAnalysis.Transversals.FiniteLaw.Events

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

def support (z y : Fin m) := (univ.erase y).erase z

def arrival (Y : Draw (Fin m) Ω) (z y : Fin m) (t : ℕ) (x : Fin m → Ω) :=
  t ≤ Y.points z (x z) ∧
    ∀ i ∈ support z y,Y.color i (x i) ≠ red

def short (Y : Draw (Fin m) Ω) (y : Fin m) (t : ℕ) (u : Ω) :=
  Y.color y u=green ∧ ¬ Y.success y t u

theorem arrive_pr (r : Y.uniform θ p) :
    Y.joint.pr (arrival Y z y t) = Y.tail z t * light θ p^(support z y).card := by
  unfold arrival
  rw [Draw.joint,independent_event Y.dist z (fun w => t ≤ Y.points z w)]
  · rw [all_part _ _ (fun i w => Y.color i w ≠ red)]
    congr 1
    exact (prod_congr rfl (fun i _ => r.live_eq i)).trans (prod_const _)
  intro x u e
  exact forall_congr' fun i => forall_congr' fun g => by rw [e i (mem_erase.mp g).1]

theorem short_pr (r : Y.uniform θ p) (h : 0 < θ*p) :
    (Y.dist y).pr (short Y y t)=θ*p*(1-Y.raw y t) := by
  rw [show short Y y t=(fun u => Y.color y u=green ∧ ¬Y.success y t u) from rfl,
    Law.pr_complement _ _ _ (fun _ e => e.1)]
  change Y.greenP y - _ = _
  rw [Y.success_pr y t (by rw [(r y).1];exact h),(r y).1]
  ring

theorem from_other (r : Y.uniform θ p) (h : 0 < θ*p) (n : z ≠ y) :
    Y.joint.pr (fun x => short Y y t (x y) ∧ arrival Y z y t x) =
      θ*p*(1-Y.raw y t)*(Y.tail z t * light θ p^(support z y).card) := by
  rw [Draw.joint,independent_event Y.dist y (short Y y t) (arrival Y z y t)]
  · rw [short_pr r h,←arrive_pr r];rfl
  intro x u e
  unfold arrival
  rw [e _ n]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun g => by
    rw [e i (mem_erase.mp (mem_erase.mp g).2).1]

theorem arrival_advance {x : Fin m → Ω} (v : short Y y t (x y)) (b : arrival Y z y t x) :
    (Y.after (sweep m)).success y t x := by
  refine ⟨v.1,?_⟩
  have e : Clear (Y.inks x) (Ioc z y) := by
    intro i a
    by_cases n : i=y
    · subst i;rw [Draw.inks,v.1];decide
    exact b.2 i (mem_erase.mpr ⟨(mem_Ioc.mp a).1.ne',mem_erase.mpr ⟨n,mem_univ _⟩⟩)
  exact (show t ≤ Y.scores x z from b.1).trans ((Nat.le_add_right _ _).trans (interval_score _ e))

def trim (ε x : ℝ) := min (x/ε) 1

theorem trim_start (g : ε ≤ θ*p) (e : 0 < ε) (r : X.uniform θ p) (i : A) (t : ℕ) :
    X.raw i t ≤ trim ε (X.tail i t) := by
  apply le_min _ (X.raw_le ..)
  rw [le_div_iff₀ e]
  have u := (r i).1
  have l : ε ≤ X.greenP i := g.trans_eq u.symm
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right l (X.raw_pos ..)).trans
  rw [←X.success_pr i t (e.trans_le l)]
  exact Law.pr_mono _ fun _ h => h.2

theorem recovery (r : Y.uniform θ p) (h : 0 < θ*p) (n : z ≠ y) :
    Y.raw y t+(1-Y.raw y t)*Y.tail z t*light θ p^(support z y).card ≤
      (Y.after (sweep m)).raw y t := by
  have a := Y.joint.pr_add
    (f:=fun x => Y.success y t (x y))
    (g:=fun x => short Y y t (x y) ∧ arrival Y z y t x)
    (h:=(Y.after (sweep m)).success y t)
    (fun x q => ⟨q.1,q.2.trans (stay_score (Y.inks x) (Y.scores x) y)⟩)
    (fun _ q => arrival_advance q.1 q.2)
    (fun _ v q => q.1.2 v)
  rw [Y.project y (Y.success y t),from_other r h n,Y.success_pr y t (by rw [(r y).1];exact h),
    (r y).1] at a
  have e := r.after (sweep m)
  have l := (e y).1
  have m' := (Y.after (sweep m)).success_pr y t (h.trans_eq l.symm)
  rw [l] at m'
  apply le_of_mul_le_mul_left _ h
  apply le_trans _ (a.trans_eq m')
  ring_nf
  exact le_rfl

theorem recover_trim (r : Y.uniform θ p) (h : 0 < θ*p) (n : z ≠ y)
    (v : 0 ≤ light θ p) (b : light θ p ≤ 1) (e : 0 < ε) (t : ℕ) :
    Y.raw y t+ε*light θ p^m*(trim ε (Y.tail z t)-Y.raw y t) ≤
      (Y.after (sweep m)).raw y t := by
  apply le_trans _ (recovery r h n)
  apply add_le_add le_rfl
  have h1 := Y.raw_pos y t
  have h2 := Y.raw_le y t
  have h3 := Y.tail_pos z t
  have k : ε*trim ε (Y.tail z t) ≤ Y.tail z t :=
    (mul_le_mul_of_nonneg_left (min_le_left ..) e.le).trans_eq (mul_div_cancel₀ _ e.ne')
  have l : trim ε (Y.tail z t) - Y.raw y t ≤
      (1-Y.raw y t)*trim ε (Y.tail z t) := by
    nlinarith [show trim ε (Y.tail z t) ≤ 1 from min_le_right ..]
  have g : (support z y).card ≤ m := by simpa using card_le_univ (support z y)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one v b g)
    (mul_nonneg (sub_nonneg.mpr h2) h3))
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg v _)
  apply (mul_le_mul_of_nonneg_left l e.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h2)

end
end EpsNets3D.Transversals.Switch
