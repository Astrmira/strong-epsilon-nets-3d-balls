module

public import EpsNetsAnalysis.Transversals.Wire.Lead

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

namespace Code

variable (c : Code A)

def level (x : A) := 4*(c.h x+1)
def base (x : A) (t : ℝ) := t^(c.level x)

/-- 每个样本有自己的微扰编号，允许复制表项而不引入重合点。 -/
def site (x : A) (i : ℕ) (t : ℝ) := c.base x t * (1+t*i)

theorem base_cont (x : A) : Continuous (c.base x) := continuous_id.pow _

theorem site_cont (x : A) (i : ℕ) : Continuous (c.site x i) :=
  (c.base_cont x).mul (continuous_const.add (continuous_id.mul continuous_const))

@[simp] theorem base_zero (x : A) : c.base x 0 = 0 := by
  exact zero_pow (by unfold level;omega)

theorem base_order (x : A) : Lead (c.base x) (c.level x) :=
  ⟨fun _ => 1,continuousAt_const,zero_lt_one,by simp [base]⟩

theorem site_order (x : A) (i : ℕ) : Lead (c.site x i) (c.level x) :=
  ⟨fun t => 1+t*i,continuousAt_const.add (continuousAt_id.mul continuousAt_const),by simp,
    fun _ => rfl⟩

theorem separate (x y : A) {i j : ℕ} (ne : i ≠ j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c.site x i t ≠ c.site y j t := by
  rcases lt_trichotomy (c.h x) (c.h y) with h|h|h
  · have lt : c.level x < c.level y := by unfold level;omega
    exact ((c.site_order y j).divBy.smaller (c.site_order x i) lt).mono (fun _ l => l.ne')
  · have e := c.height_inj h
    subst y
    filter_upwards [tiny_pos,(c.base_order x).pos] with t a b
    intro g
    have q := mul_left_cancel₀ b.ne' (show c.base x t*(1+t*i)=c.base x t*(1+t*j) from g)
    have p : (i:ℝ) = j := mul_left_cancel₀ a.ne' (add_left_cancel q)
    exact ne (by exact_mod_cast p)
  have lt : c.level y < c.level x := by unfold level;omega
  exact ((c.site_order x i).divBy.smaller (c.site_order y j) lt).mono (fun _ l => l.ne)

theorem site_inj {I : Type} [Finite I] (s : I → A) {v : I → ℕ} (inj : Function.Injective v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (fun i => c.site (s i) (v i) t) := by
  change ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, c.site (s i) (v i) t = c.site (s j) (v j) t → i=j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i=j
  · exact Eventually.of_forall fun _ _ => h
  exact (c.separate (s i) (s j) (inj.ne h)).mono fun _ a b => (a b).elim

/-- 第一项是横坐标的正二次项，右侧是中心与横坐标的交叉项。 -/
def test (x z : A) (i : ℕ) (f g : ℝ → ℝ) (t : ℝ) :=
  c.site z i t ^ 2 + c.base x t ^ 2 * g t < c.site z i t * c.base x t * f t

variable {f g : ℝ → ℝ} {x z : A}

theorem low (i : ℕ) (h : c.h z ≤ c.h x)
    (cf : ContinuousAt f 0) (u : f 0 < 1) (a : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ g t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬c.test x z i f g t := by
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), c.base x t * f t < c.site z i t := by
    rcases h.eq_or_lt with e|e
    · have hz := c.height_inj e
      subst z
      have cg : ContinuousAt (fun t : ℝ => 1+t*i) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      filter_upwards [(c.base_order x).pos,near_lt cf cg (by simpa using u)] with t b d
      exact mul_lt_mul_of_pos_left d b
    have l : c.level z < c.level x + 0 := by unfold level; omega
    exact ((c.base_order x).divBy.mul (show DivBy f 0 from ⟨f,cf,by simp⟩)).smaller
      (c.site_order z i) l
  filter_upwards [p,(c.site_order z i).pos,a] with t b d v
  unfold test
  rw [mul_assoc,pow_two]
  exact not_lt_of_ge ((mul_lt_mul_of_pos_left b d).le.trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) v)))

theorem accept (i : ℕ) (h : c.h x < c.h z) (cf : ContinuousAt f 0) (p : 0 < f 0)
    (b : DivBy g k) (gap : c.level z < c.level x + k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c.test x z i f g t := by
  have o := c.site_order z i
  have a := c.base_order x
  have u := (o.mul a).mul (Lead.constant cf p)
  let l := c.level z + c.level x + 0 + 1
  have v : l ≤ c.level z+c.level z := by unfold l level;omega
  have w : l ≤ c.level x+c.level x+k := by unfold l;omega
  exact ((o.sq.divBy.shift v).add ((a.sq.divBy.mul b).shift w)).smaller u (by unfold l;omega)

theorem reject (i : ℕ) (cf : ContinuousAt f 0)
    (b : Lead g k) (gap : c.level x + k < c.level z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬c.test x z i f g t := by
  have u := ((c.site_order z i).divBy.mul (c.base_order x).divBy).mul
    (show DivBy f 0 from ⟨f,cf,by simp⟩)
  filter_upwards [u.smaller ((c.base_order x).sq.mul b) (by omega)] with t a
  exact not_lt_of_ge (a.le.trans (le_add_of_nonneg_left (sq_nonneg _)))

end Code

end Wire

end
end EpsNets3D.Transversals.Switch
