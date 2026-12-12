module

public import EpsNetsAnalysis.BinaryVC

@[expose] public section

namespace EpsNets3D.SampleBound
noncomputable section
open scoped Classical
open Finset

variable {α ρ : Type} {m : ℕ}

abbrev Word (α : Type) (m : ℕ) := Fin m → α
abbrev Pair (α : Type) (m : ℕ) := Word α m × Word α m

def mask (P : α → Prop) (x : Word α m) := univ.filter (fun i => P (x i))

def traces (R : ρ → α → Prop) (x : Word α m) : Finset (Finset (Fin m)) :=
  univ.filter fun s => ∃ A, mask (R A) x = s

theorem mem_traces (R : ρ → α → Prop) (x : Word α m) (A : ρ) :
    mask (R A) x ∈ traces R x := mem_filter.mpr ⟨mem_univ _,A,rfl⟩

def event (R : ρ → α → Prop) (h : ℕ) (z : Pair α m) :=
  ∃ A, (∀ i, ¬ R A (z.1 i)) ∧ h ≤ (mask (R A) z.2).card

private def exchange (i : Fin m) (z : Word α m × α) : Word α m × α :=
  (Function.update z.1 i z.2,z.1 i)

private theorem exchange_twice (i : Fin m) (z : Word α m × α) :
    exchange i (exchange i z) = z := by simp [exchange]

variable [Fintype α]

/-- 通过交换第 i 项与额外的字母，精确算出命中次数的总和。 -/
theorem total_hits (P : α → Prop) :
    Fintype.card α * (∑ x : Word α m, (mask P x).card) =
    Fintype.card (Word α m)*m*(univ.filter P).card := by
  have coord (i : Fin m) :
      Fintype.card α * (∑ x : Word α m, if P (x i) then 1 else 0) =
        Fintype.card (Word α m)*(univ.filter P).card := by
    let e : Word α m × α ≃ Word α m × α := ⟨exchange i,exchange i,exchange_twice i,exchange_twice i⟩
    let val : α → ℕ := fun a => if P a then 1 else 0
    have f := e.sum_comp (fun z => val z.2)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at f
    simp only [e,Equiv.coe_fn_mk,exchange,sum_const,card_univ,smul_eq_mul,← mul_sum] at f
    simpa only [val,card_filter] using f
  simp only [mask,card_filter]
  rw [sum_comm,mul_sum]
  simp only [coord, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,card_filter]
  ring

theorem many_seconds [Nonempty α] (R : ρ → α → Prop) (x : Word α m)
    {D h : ℕ} (hh : 0 < h) (hm : m = 2*D*h) (A : ρ)
    (mass : Fintype.card α ≤ D*(univ.filter (R A)).card)
    (miss : ∀ i, ¬ R A (x i)) :
    Fintype.card (Word α m) ≤ 2*D*(univ.filter (fun y => event R h (x,y))).card := by
  let L := ∑ y : Word α m, (mask (R A) y).card
  let n := Fintype.card (Word α m)
  let K := (univ.filter (fun y => event R h (x,y))).card
  have lo : n*(2*h) ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := α))
    unfold L
    rw [total_hits]
    calc
      _ ≤ (D*(univ.filter (R A)).card)*(n*(2*h)) := Nat.mul_le_mul_right _ mass
      _ = _ := by unfold n; rw [hm]; ring
  have hi : L ≤ n*h + m*K := by
    have hle (y : Word α m) :
        (mask (R A) y).card ≤ h + m*(if event R h (x,y) then 1 else 0) := by
      split
      · have h' := card_le_univ (mask (R A) y)
        rw [Fintype.card_fin] at h'
        omega
      · rename_i he
        have : ¬ h ≤ (mask (R A) y).card := fun e => he ⟨A,miss,e⟩
        omega
    have e := sum_le_sum (s := univ) (fun y _ => hle y)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← card_filter] at e
    exact e
  change n ≤ 2*D*K
  apply Nat.le_of_mul_le_mul_right _ hh
  nlinarith only [lo,hi,congrArg (fun a => a*K) hm]

/-- 如果任何长度 m 的样本都漏掉重范围，则有足够多的坏样本对。 -/
theorem many_pairs [Nonempty α] (R : ρ → α → Prop) {D h : ℕ}
    (hh : 0 < h) (hm : m = 2*D*h)
    (fail : ∀ x : Word α m, ∃ A, Fintype.card α ≤ D*(univ.filter (R A)).card ∧
      ∀ i, ¬ R A (x i)) :
    Fintype.card (Pair α m) ≤ 2*D*(univ.filter (event R h : Pair α m → Prop)).card := by
  have e (x : Word α m) := (fail x).elim fun A hA => many_seconds R x hh hm A hA.1 hA.2
  have s := sum_le_sum (s := univ) (fun x _ => e x)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at s
  rw [Fintype.card_prod,card_filter,Fintype.sum_prod_type]
  simpa only [card_filter] using s

end
end EpsNets3D.SampleBound
