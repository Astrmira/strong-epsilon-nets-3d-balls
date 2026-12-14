module

public import EpsNetsAnalysis.SubstitutionModel
public import EpsNetsAnalysis.BinaryBalls

@[expose] public section

namespace EpsNets3D.Substitution
noncomputable section
open scoped Classical
open Finset

open BinaryGrid

open Filter Topology
abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ

def planarPower (E : ContinuousAxisEllipse2 ℝ) (p : Plane) :=
  E.al*(p.1-E.cx)^2 + E.bt*(p.2-E.cy)^2 - E.rSq

theorem planarInside (E : ContinuousAxisEllipse2 ℝ) (p : Plane) :
    E.contains p ↔ planarPower E p < 0 := by
  simp [planarPower,ContinuousAxisEllipse2.contains,sq]

def planarModel : Model ContinuousAxisEllipse2.contains planarPower where
  mix s u := (u.1.1 + s*u.2.1,u.1.2 + s*u.2.2)
  shrink s x E := if hs : 0 < s then
    ⟨E.al,E.bt,x.1+s*E.cx,x.2+s*E.cy,s^2*E.rSq,E.al_pos,E.bt_pos,
      mul_pos (sq_pos_of_pos hs) E.rSq_pos⟩ else E
  G E x z y s := E.al*(z.1+s*y.1-(x.1+s*E.cx))^2 +
    E.bt*(z.2+s*y.2-(x.2+s*E.cy))^2-s^2*E.rSq
  inside := planarInside
  parentCont := by intros; unfold planarPower; dsimp only; fun_prop
  start := by intros; simp
  inner := by
    intro s hs x y E
    simp only [dite_eq_left hs,planarPower]
    ring
  outerCont := by intros; fun_prop
  outer := by
    intro s hs x z y E
    simp only [dite_eq_left hs,planarPower]
  outPos := by
    intro E x z y ne
    simp only [zero_mul,add_zero,show (0:ℝ)^2 = 0 by norm_num,sub_zero]
    by_cases h : z.1 = x.1
    · have h' : z.2 ≠ x.2 := fun e => ne (Prod.ext h e).symm
      exact add_pos_of_nonneg_of_pos (mul_nonneg E.al_pos.le (sq_nonneg _))
        (mul_pos E.bt_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h')))
    exact add_pos_of_pos_of_nonneg (mul_pos E.al_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (mul_nonneg E.bt_pos.le (sq_nonneg _))
  separate := by
    intro x y z w ne
    by_cases h : x.1 ≠ z.1 ∨ y.1 ≠ w.1
    · exact (coord_sep h).mono fun _ hs e => hs (congrArg Prod.fst e)
    push Not at h
    have h' : x.2 ≠ z.2 ∨ y.2 ≠ w.2 := by
      by_contra! eq
      exact ne (Prod.ext (Prod.ext h.1 eq.1) (Prod.ext h.2 eq.2))
    exact (coord_sep h').mono fun _ hs e => hs (congrArg Prod.snd e)

def ballModel : Model ContinuousBall3.contains power where
  mix s u := (u.1.1+s*u.2.1,u.1.2.1+s*u.2.2.1,u.1.2.2+s*u.2.2.2)
  shrink s x C := if hs : 0 < s then
    ⟨x.1+s*C.cx,x.2.1+s*C.cy,x.2.2+s*C.cz,s^2*C.rSq,mul_pos (sq_pos_of_pos hs) C.rSq_pos⟩ else C
  G C x z y s := (z.1+s*y.1-(x.1+s*C.cx))^2 + (z.2.1+s*y.2.1-(x.2.1+s*C.cy))^2 +
      (z.2.2+s*y.2.2-(x.2.2+s*C.cz))^2-s^2*C.rSq
  inside := contains_power
  parentCont := by intros; unfold power; dsimp only; fun_prop
  start := by intros; simp
  inner := by
    intro s hs x y E
    simp only [dite_eq_left hs,power]
    ring
  outerCont := by intros; fun_prop
  outer := by
    intro s hs x z y E
    simp only [dite_eq_left hs,power]
  outPos := by
    intro E x z y ne
    simp only [zero_mul,add_zero,show (0:ℝ)^2 = 0 by norm_num,sub_zero]
    by_cases h : z.1 = x.1
    · by_cases h' : z.2.1 = x.2.1
      · have h'' : z.2.2 ≠ x.2.2 := fun e => ne (Prod.ext h (Prod.ext h' e)).symm
        exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h''))
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)) (sq_nonneg _)
  separate := by
    intro x y z w ne
    by_cases h : x.1 ≠ z.1 ∨ y.1 ≠ w.1
    · exact (coord_sep h).mono fun _ hs e => hs (congrArg Prod.fst e)
    push Not at h
    by_cases h' : x.2.1 ≠ z.2.1 ∨ y.2.1 ≠ w.2.1
    · exact (coord_sep h').mono fun _ hs e => hs (Prod.mk.inj (Prod.mk.inj e).2).1
    push Not at h'
    have h'' : x.2.2 ≠ z.2.2 ∨ y.2.2 ≠ w.2.2 := by
      by_contra! eq
      exact ne (Prod.ext (Prod.ext h.1 (Prod.ext h'.1 eq.1)) (Prod.ext h.2 (Prod.ext h'.2 eq.2)))
    exact (coord_sep h'').mono fun _ hs e => hs (Prod.mk.inj (Prod.mk.inj e).2).2

theorem planar_seed : Seed ContinuousAxisEllipse2.contains planarPower := by
  intro d hd
  apply seed_from_grid hd (ellipsePoint d) (testEllipse d)
  intro q hq r hr
  refine ⟨ellipse_iff hr hq,?_⟩
  by_cases h : hit d q r
  · exact ((planarInside _ _).mp ((ellipse_iff hr hq).mpr h)).ne
  have hp : 0 < V d q.2 := zero_lt_one.trans_le (V_one _ _)
  have eq : planarPower (testEllipse d q) (ellipsePoint d r) =
      disc (A d q.1) (v d q.2) (X d r) (Y d r ^ 2) := by
    simp only [planarPower,testEllipse,tangentEllipse,ellipsePoint,disc,v]
    field_simp
    ring
  rw [eq]
  exact ((ellipse_signs hr hq).2 h).ne'

theorem ball_seed : Seed ContinuousBall3.contains power := by
  intro d hd
  obtain ⟨n,hl,hs⟩ := uniform_scale d
  let l := 1/((n:ℝ)+1)
  have ht : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 ≤ 1/2 := by norm_num
  apply seed_from_grid hd (ballPoint d (1/2) l)
    (fun q => cap (1/2) l (A d q.1) (v d q.2) ht (v_range _ _))
  intro q hq r hr
  have e := ball_signs hr hq ht hl.1 (hs q hq r hr)
  rw [contains_power]
  by_cases h : hit d q r
  · exact ⟨iff_of_true (e.1 h) h,(e.1 h).ne⟩
  · exact ⟨iff_of_false (e.2 h).not_gt h,(e.2 h).ne'⟩

/-- 任意长的深度表只需同一个底集。量词 l、d、r 遍历每一种切分，允许相同深度重复。 -/
theorem simultaneous_scales (ds : List ℕ) (pos : ∀ d ∈ ds, 1 ≤ d) :
    (∃ P : Finset Space, P.card = mass ds ∧ ∀ l d r, ds = l ++ d::r →
      ∀ N, StrongNet ContinuousBall3.contains (1/((mass l:ℝ)*2^d)) P N →
        mass l*(labels d).card ≤ 2*N.card) ∧
    (∃ P : Finset Plane, P.card = mass ds ∧ ∀ l d r, ds = l ++ d::r →
      ∀ N, StrongNet ContinuousAxisEllipse2.contains (1/((mass l:ℝ)*2^d)) P N →
        mass l*(labels d).card ≤ 2*N.card) :=
  ⟨common_sample ball_seed ballModel.closed ds pos,
    common_sample planar_seed planarModel.closed ds pos⟩

theorem scale_constant {d t k : ℕ} (hd : 1 ≤ d) (ht : 0 < t) (h : t*(labels d).card ≤ 2*k) :
    ((d:ℝ)+3) / 8 ≤ 1/((t:ℝ)*2^d)*k := by
  have e : 4*((labels d).card : ℝ) = (d+3:ℝ)*2^d := by exact_mod_cast labels_card hd
  have he : (t:ℝ)*(labels d).card ≤ 2*k := by exact_mod_cast h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [congrArg (fun z : ℝ => (t:ℝ)*z) e,he]

end
end EpsNets3D.Substitution
