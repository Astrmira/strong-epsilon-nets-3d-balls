module

public import EpsNetsAnalysis.Transversals.Wire.Realize

@[expose] public section

namespace EpsNets3D.Transversals.Switch
noncomputable section
open scoped Classical
open Finset

variable {A B : Type} {m k e : ℕ}

namespace Wire

open Filter Topology Real

variable {J : Type} [Fintype J] {G : Chip A} {c : Code A}

/-- 两轴相切，且位于第一象限。 -/
def Quadrant := {Q : Omit.Touch // 0 < Q.val.cx ∧ 0 < Q.val.cy}
def quadrant (q : Quadrant) := Omit.touches q.val

theorem quadrant_lift : Shallow.Lifted quadrant 4 :=
  Omit.sublift Omit.touches_lift (fun q : Quadrant => q.val)

def oval (w v : ℝ) (u : 0 < w) (p : 0 < v) : Quadrant :=
  ⟨⟨⟨v^2,(w/8)^2,w/8,v,v^2*(w/8)^2,by positivity,by positivity,by positivity⟩,
    rfl,mul_comm _ _⟩,by dsimp; positivity,p⟩

theorem oval_test {w v : ℝ} (u : 0 < w) (p : 0 < v) (a b : ℝ) :
    quadrant (oval w v u p) (a,b) ↔
    a^2 + w^2 * ((b-v)^2 * (1/(64*v^2))) < a*w*(1/4) := by
  simp only [quadrant,oval,Omit.touches,ContinuousAxisEllipse2.contains]
  field_simp
  constructor <;> intro h <;> linarith

theorem Fits.oval (h : Fits c G) (a j : J) (x y z : A) (i : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (c.test x z i (fun _ => 1/4)
      (fun t => (ordinate c j (G.move z) t-ordinate c a y t)^2 *
        (1/(64*ordinate c a y t ^ 2))) t ↔ j=a ∧ z ∈ G.hit x y) := by
  let f := fun t => 1/(64*ordinate c a y t ^ 2)
  have q := offset_pos a
  have cf : ContinuousAt f 0 := continuousAt_const.div
    (continuousAt_const.mul ((ordinate_cont _ _ _).continuousAt.pow _)) (by simp [q.ne'])
  have fp : 0 < f 0 := by simp only [f,ordinate_zero];positivity
  by_cases e : j=a
  · subst j
    simpa only [ordinate,add_sub_add_left_eq_sub,f,true_and,eq_self_iff_true] using
      h.active x y z i (f:=fun _ => 1/4) continuousAt_const (by norm_num) (by norm_num) cf fp
  have ne : ordinate c j (G.move z) 0 - ordinate c a y 0 ≠ 0 := by
    simpa only [ordinate_zero] using sub_ne_zero.mpr (offsets.ne e)
  have cg : ContinuousAt (fun t => (ordinate c j (G.move z) t-ordinate c a y t)^2 * f t) 0 :=
    (((ordinate_cont _ _ _).continuousAt.sub (ordinate_cont _ _ _).continuousAt).pow _).mul cf
  exact (c.inactive x z i (f:=fun _ => 1/4) continuousAt_const (by norm_num) cg
    (mul_pos (sq_pos_of_ne_zero ne) fp)).mono fun _ r => iff_of_false r (fun a => e a.1)

theorem quadrant_tables : Implements quadrant 1 := by
  intro A I J _ _ _ G l j z
  obtain ⟨c,h⟩ := l.code
  have u := eventually_all.mpr fun a : J => eventually_all.mpr fun x : A =>
    eventually_all.mpr fun y : A => eventually_all.mpr fun i : I =>
      h.oval a (j i) x y (z i) (number i)
  have w := eventually_all.mpr fun x : A => (c.base_order x).pos
  have v := eventually_all.mpr fun a : J => eventually_all.mpr fun y : A => ordinate_pos c a y
  obtain ⟨t,f,p,q,e⟩ := ((c.site_inj z numbers).and (w.and (v.and u))).exists
  refine ⟨fun i => (c.site (z i) (number i) t,ordinate c (j i) (G.move (z i)) t),
    fun i k b => f (congrArg Prod.fst b),?_⟩
  intro a x y
  refine ⟨oval _ _ (p x) (q (a 0) (y 0)),?_⟩
  intro i
  rw [oval_test]
  refine (e (a 0) x (y 0) i).trans ?_
  constructor
  · exact fun r => ⟨0,r⟩
  rintro ⟨k,r⟩
  rwa [Subsingleton.elim k 0] at r

theorem touch_tables : Implements Omit.touches 1 :=
  quadrant_tables.extend (fun q => q.val) fun _ _ => Iff.rfl

theorem ellipse_tables : Implements (ContinuousAxisEllipse2.contains (F:=ℝ)) 1 :=
  touch_tables.extend (fun q => q.val) fun _ _ => Iff.rfl

end Wire

end
end EpsNets3D.Transversals.Switch
