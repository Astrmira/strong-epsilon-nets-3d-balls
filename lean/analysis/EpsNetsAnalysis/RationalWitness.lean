module

public import EpsNetsAnalysis.BinaryBits

@[expose] public section

namespace EpsNets3D.BinaryGrid
noncomputable section
open scoped Classical
open Finset


def Coord (n : ℕ) (p : ℝ × ℝ × ℝ) :=
  Bits n p.1 ∧ Bits n p.2.1 ∧ Bits n p.2.2

def Coeff (n : ℕ) (C : ContinuousBall3 ℝ) :=
  Bits n C.cx ∧ Bits n C.cy ∧ Bits n C.cz ∧ Bits n C.rSq

def budget (m d : ℕ) := 128*(m+1+8^d)

theorem lift_bits {m : ℕ} {t : ℝ} (ht : Bits (m+1) t) (d : ℕ) (r : Label) :
    Coord (budget m d) (ballPoint d t (fine d) r) := by
  have l : Bits (16*8^d) (fine d) := Bits.neg _
  have y := (Y_bits d r).pow 2
  unfold budget
  exact ⟨(((Bits.two.mul (ht.pow 2)).mul l).mul (X_bits d r)).mono (by omega),
    (((Bits.two.mul ht).mul l).mul y).mono (by omega),
    (((Bits.two.mul (ht.pow 2)).mul (l.pow 2)).mul (y.pow 2)).mono (by omega)⟩

theorem cap_bits {m : ℕ} {t : ℝ} (ht : Bits (m+1) t) (d : ℕ) (q : Cell)
    (hu : 0 < t ∧ t ≤ 1/2) :
    Coeff (budget m d) (cap t (fine d) (A d q.1) (v d q.2) hu (v_range _ _)) := by
  have l : Bits (16*8^d) (fine d) := Bits.neg _
  have y := ((Bits.two.mul (ht.pow 3)).mul l).mul (v_bits d q.2)
  have z := Bits.one.sub ((ht.pow 2).mul ((v_bits d q.2).pow 2))
  unfold budget
  exact ⟨(((Bits.two.mul (ht.pow 2)).mul l).mul (A_bits d q.1)).mono (by omega),
    y.mono (by omega),z.mono (by omega),((y.pow 2).add (z.pow 2)).mono (by omega)⟩

/-- 固定半径窗口后，所有深度共享一个额外精度参数。点、球心及平方半径均有界。 -/
theorem rational_grid {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, ∀ d : ℕ, ∃ (p : Label → ℝ × ℝ × ℝ) (F : Cell → ContinuousBall3 ℝ),
      (∀ r, cylinder (p r) ∧ Coord (budget m d) (p r)) ∧
      (∀ q, Restricted δ (F q) ∧ Coeff (budget m d) (F q)) ∧
      ∀ q ∈ cells d, ∀ r ∈ labels d,
        ((F q).contains (p r) ↔ hit d q r) ∧ power (F q) (p r) ≠ 0 := by
  obtain ⟨m,e⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 2)
  let t : ℝ := 1/2^(m+1)
  have ht : 0 < t ∧ t ≤ 1/2 := by
    refine ⟨by unfold t; positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.succ_le_succ (Nat.zero_le m)))
  have he : t < δ := by
    rw [div_lt_iff₀ hd] at e
    unfold t
    rw [div_lt_iff₀ (by positivity),pow_succ]
    linarith
  have hs : t^2 < δ := by nlinarith [ht.1,ht.2]
  refine ⟨m,fun d => ⟨ballPoint d t (fine d),
    fun q => cap t (fine d) (A d q.1) (v d q.2) ht (v_range _ _),
    fun r => ⟨on_cylinder _ _ _ _,lift_bits (Bits.neg (m+1)) d r⟩,
    fun q => ⟨cap_restricted ht (v_range _ _) (A_range _ _) (fine_small d) hs,
      cap_bits (Bits.neg (m+1)) d q ht⟩,?_⟩⟩
  intro q hq r hr
  have e := ball_signs hr hq ht (fine_small d).1 (fine_safe d q r)
  rw [contains_power]
  by_cases h : hit d q r
  · exact ⟨iff_of_true (e.1 h) h,(e.1 h).ne⟩
  exact ⟨iff_of_false (e.2 h).not_gt h,(e.2 h).ne'⟩

private theorem on_all {α : Type} (d : ℕ) (p : Label → α) (Q : α → Prop) (h : ∀ r, Q (p r)) :
    ∀ x ∈ (labels d).image p, Q x := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  exact h r

theorem rational_hard {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∃ (d : ℕ) (P : Finset (ℝ × ℝ × ℝ)),
        (2:ℝ)/3 ≤ ε*2^d ∧ ε*2^d ≤ (4:ℝ)/3 ∧
        (∀ p ∈ P, cylinder p ∧ Coord (budget m d) p) ∧
        Hard (fun C : {C // Restricted δ C ∧ Coeff (budget m d) C} => C.val.contains) ε P := by
  obtain ⟨m,h⟩ := rational_grid hd
  refine ⟨m,?_⟩
  intro ε he hu
  obtain ⟨d,l,f,g,u⟩ := choose_depth he hu
  obtain ⟨p,F,a,b,c⟩ := h d
  have rep : Represents (fun C : {C // Restricted δ C ∧ Coeff (budget m d) C} =>
      C.val.contains) d p := fun q hq => ⟨⟨F q,b q⟩,fun r hr => (c q hq r hr).1⟩
  refine ⟨d,_,f,g,?_,rep.lower l he u⟩
  exact on_all d p (fun x => cylinder x ∧ Coord (budget m d) x) a

end
end EpsNets3D.BinaryGrid
