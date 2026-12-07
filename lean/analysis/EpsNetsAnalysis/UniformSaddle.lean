module

public import EpsNetsAnalysis.GeometricNets
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace EpsNets3D
noncomputable section
open scoped Classical BigOperators

/-- 平面点的鞍面提升；有理尺度和有理点给出有理的三个坐标。 -/
def saddlePoint {K : Type} [Field K] (h : K) (p : K × K) : K × K × K :=
  (p.1, p.2, h * (p.1 ^ 2 - p.2 ^ 2))

/-- 以同一公式在有理域和实数域构造球心以及半径平方。 -/
def saddleParams {K : Type} [Field K] (h a b u v ρ : K) : (K × K × K) × K :=
  let x := 2 * a * u / (a+b)
  let y := 2 * b * v / (a+b)
  let z := (b-a) / (2*h*(a+b))
  ((x,y,z), x^2 + y^2 + z^2 - 2*(a*u^2 + b*v^2 - ρ)/(a+b))

def ellipseResidual (E : ContinuousAxisEllipse2 ℝ) (p : ℝ × ℝ) : ℝ :=
  E.al*(p.1-E.cx)^2 + E.bt*(p.2-E.cy)^2 - E.rSq

private def normResidual (E : ContinuousAxisEllipse2 ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ellipseResidual E p / (E.al + E.bt)

def saddleDistSq (p c : ℝ × ℝ × ℝ) : ℝ :=
  (p.1-c.1)^2 + (p.2.1-c.2.1)^2 + (p.2.2-c.2.2)^2

private theorem saddle_power (h : ℝ) (hh : h ≠ 0) (E : ContinuousAxisEllipse2 ℝ) (p : ℝ × ℝ) :
    let bc := saddleParams h E.al E.bt E.cx E.cy E.rSq
    saddleDistSq (saddlePoint h p) bc.1 - bc.2 =
      normResidual E p + (h*(p.1^2-p.2^2))^2 := by
  have hd : E.al + E.bt ≠ 0 := ne_of_gt (add_pos E.al_pos E.bt_pos)
  dsimp [saddleParams, saddlePoint, saddleDistSq, normResidual, ellipseResidual]
  field_simp [hh,hd]
  ring

/-- 统一有理尺度同时保持全部点和椭圆之间的严格符号，也照顾不含样本的椭圆。 -/
theorem uniform_saddle_lift (P : Finset (ℝ × ℝ)) (Es : Finset (ContinuousAxisEllipse2 ℝ))
    (sep : ∀ E ∈ Es, ∀ p ∈ P, ellipseResidual E p ≠ 0) :
    ∃ h : ℚ, 0 < h ∧ ∀ E ∈ Es, ∃ B : ContinuousBall3 ℝ,
      ((B.cx, B.cy, B.cz), B.rSq) = saddleParams (h : ℝ) E.al E.bt E.cx E.cy E.rSq ∧
      ∀ p ∈ P, (B.contains (saddlePoint (h : ℝ) p) ↔ E.contains p) ∧
        saddleDistSq (saddlePoint (h : ℝ) p) (B.cx,B.cy,B.cz) ≠ B.rSq := by
  classical
  let T := P ∪ Es.image (fun E => (E.cx,E.cy))
  let w (E : ContinuousAxisEllipse2 ℝ) (p : ℝ × ℝ) :=
    (p.1^2-p.2^2)^2 / |normResidual E p|
  have hw E p : 0 ≤ w E p := div_nonneg (sq_nonneg _) (abs_nonneg _)
  let M := ∑ E ∈ Es, ∑ p ∈ T, w E p
  have hm : 0 ≤ M := Finset.sum_nonneg (fun E _ => Finset.sum_nonneg (fun p _ => hw E p))
  obtain ⟨n,hn⟩ := exists_nat_gt (M + 1)
  have hn1 : 1 < (n : ℝ) := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn1.le)]
  let h : ℚ := (n : ℚ)⁻¹
  have hq : 0 < h := inv_pos.mpr (by exact_mod_cast hn0)
  have hc : (h : ℝ) = (n : ℝ)⁻¹ := by simp [h]
  have hpos : (0:ℝ) < h := by exact_mod_cast hq
  have small E (he : E ∈ Es) p (hp : p ∈ T) (hf : normResidual E p ≠ 0) :
      ((h : ℝ)*(p.1^2-p.2^2))^2 < |normResidual E p| := by
    have h1 := Finset.single_le_sum (fun i (_ : i ∈ T) => hw E i) hp
    have h2 := Finset.single_le_sum (s := Es)
      (f := fun e => ∑ j ∈ T, w e j) (fun e _ => Finset.sum_nonneg (fun j _ => hw e j)) he
    have hl : w E p < (n:ℝ)^2 := lt_of_le_of_lt (le_trans h1 h2) (by change M < _; linarith)
    have hc' := (div_lt_iff₀ (abs_pos.mpr hf)).mp hl
    rw [hc, mul_pow, inv_pow, inv_mul_eq_div]
    exact (div_lt_iff₀ (sq_pos_of_pos hn0)).mpr (by linarith)
  refine ⟨h,hq,?_⟩
  intro E he
  let bc := saddleParams (h : ℝ) E.al E.bt E.cx E.cy E.rSq
  let c : ℝ × ℝ := (E.cx,E.cy)
  have hd := add_pos E.al_pos E.bt_pos
  have hneg : normResidual E c < 0 := by
    dsimp [c,normResidual,ellipseResidual]
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_sub]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos E.rSq_pos)) hd
  have hct : c ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨E,he,rfl⟩)
  have hsm := small E he c hct hneg.ne
  rw [abs_of_neg hneg] at hsm
  have hpow : saddleDistSq (saddlePoint (h:ℝ) c) bc.1 - bc.2 =
      normResidual E c + ((h:ℝ)*(c.1^2-c.2^2))^2 := saddle_power _ hpos.ne' _ _
  have hdist : 0 ≤ saddleDistSq (saddlePoint (h:ℝ) c) bc.1 := by unfold saddleDistSq; positivity
  have hr : 0 < bc.2 := by linarith
  let B : ContinuousBall3 ℝ := ⟨bc.1.1,bc.1.2.1,bc.1.2.2,bc.2,hr⟩
  refine ⟨B,rfl,?_⟩
  intro p hp
  have ell : E.contains p ↔ normResidual E p < 0 := by
    rw [normResidual, div_lt_iff₀ hd, zero_mul]
    change (_ < _) ↔ 2 * ellipseResidual E p < 0
    dsimp [ContinuousAxisEllipse2.contains, ellipseResidual]
    simp only [pow_two]
    constructor <;> intro hlt <;> linarith
  have ball : B.contains (saddlePoint (h:ℝ) p) ↔ saddleDistSq (saddlePoint (h:ℝ) p) bc.1 < bc.2 := by
    simp [B,ContinuousBall3.contains,saddleDistSq,pow_two]
  have hf : normResidual E p ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (sep E he p hp)) hd.ne'
  have hpow' := saddle_power (h:ℝ) hpos.ne' E p
  change saddleDistSq _ bc.1 - bc.2 = _ at hpow'
  change (_ ↔ _) ∧ saddleDistSq _ bc.1 ≠ bc.2
  rw [ball,ell]
  rcases lt_or_gt_of_ne hf with hi | ho
  · have hs := small E he p (Finset.mem_union_left _ hp) hf
    rw [abs_of_neg hi] at hs
    have hlt : saddleDistSq (saddlePoint (h:ℝ) p) bc.1 < bc.2 := by linarith
    exact ⟨iff_of_true hlt hi, hlt.ne⟩
  · have hgt : bc.2 < saddleDistSq (saddlePoint (h:ℝ) p) bc.1 := by
      linarith [sq_nonneg ((h:ℝ)*(p.1^2-p.2^2))]
    exact ⟨iff_of_false (not_lt_of_gt hgt) (not_lt_of_gt ho), hgt.ne'⟩

/-- 有理数据的提升点、球心与半径平方逐坐标与实数公式相容。 -/
theorem uniform_saddle_rational_parameters (h a b u v ρ : ℚ) (p : ℚ × ℚ) :
    (let q := saddlePoint h p
     ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) = saddlePoint (h : ℝ) ((p.1 : ℝ),(p.2 : ℝ))) ∧
    (let c := saddleParams h a b u v ρ
     (((c.1.1 : ℝ), (c.1.2.1 : ℝ), (c.1.2.2 : ℝ)), (c.2 : ℝ)) =
       saddleParams (h : ℝ) a b u v ρ) := by
  simp [saddlePoint,saddleParams]

end
end EpsNets3D
