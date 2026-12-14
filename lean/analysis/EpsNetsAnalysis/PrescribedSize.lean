module

public import EpsNetsAnalysis.CommonScales
public import EpsNetsAnalysis.BinaryPrimal

@[expose] public section

namespace EpsNets3D.Substitution
noncomputable section
open scoped Classical
open Finset

open BinaryGrid

variable {α ρ : Type} {R : ρ → α → Prop} {F : ρ → α → ℝ}

/-- 取完整的 t 份和部分第 t+1 份，网点投回父点时不会增加。 -/
theorem padded [Infinite α] (cl : Closed R F) {P : Finset α} {T : Finset ρ}
    (hp : P.Nonempty) (ha : Away F P T) {D M : ℕ} (_hd : 0 < D) (lo : Lower R P T D M)
    {ε : ℝ} (he : 0 < ε) (hu : ε*D ≤ 1/2) (n : ℕ) (hn : P.card ≤ n) :
    ∃ S : Finset α, S.card = n ∧ ∀ N, StrongNet R ε S N → M ≤ 2*N.card := by
  let t := n / P.card
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (card_pos.mpr hp)).mpr (by simpa)
  have tl : P.card*t ≤ n := Nat.mul_div_le _ _
  have th : n < P.card*(t+1) := by
    rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul (card_pos.mpr hp)]
    exact Nat.lt_succ_self _
  obtain ⟨Q,hQ⟩ := Infinite.exists_subset_card_eq α (t+1)
  obtain ⟨U,hU,hu'⟩ := exists_subset_card_eq (s := Q) (n := t) (by omega)
  obtain ⟨W,b,h,_⟩ := cl ha (U := ∅) (Q := Q) (by simp [Away])
  have inc : P ×ˢ U ⊆ P ×ˢ Q := fun _ hz => mem_product.mpr
    ⟨(mem_product.mp hz).1,hU (mem_product.mp hz).2⟩
  obtain ⟨L,hL,hL',sz⟩ := exists_subsuperset_card_eq inc (n := n)
    (by rwa [card_product,hu']) (by rw [card_product,hQ]; exact th.le)
  have inj : Set.InjOn b ↑L := h.inj.mono hL'
  have sz' : (L.image b).card = n := (card_image_of_injOn inj).trans sz
  refine ⟨L.image b,sz',?_⟩
  intro N hn'
  let H := L.filter (fun z => b z ∈ N)
  have le : (H.image Prod.fst).card ≤ N.card := by
    have sub : H.image b ⊆ N := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hz).2
    have inj' : Set.InjOn b ↑H := inj.mono (filter_subset _ _)
    exact card_image_le.trans ((card_image_of_injOn inj').symm.le.trans (card_le_card sub))
  apply le_trans _ (Nat.mul_le_mul_left 2 le)
  apply lo
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hL' (mem_filter.mp hz).1)).1
  intro A hA hheavy
  obtain ⟨C,_,e⟩ := h.parent A hA
  let V := (P.filter (R A)) ×ˢ U
  have hV : V ⊆ L := fun _ hz => hL (mem_product.mpr
    ⟨(mem_filter.mp (mem_product.mp hz).1).1,(mem_product.mp hz).2⟩)
  have sub : V.image b ⊆ (L.image b).filter (R C) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx',hy⟩ := mem_product.mp hx
    obtain ⟨hx',hh⟩ := mem_filter.mp hx'
    exact mem_filter.mpr ⟨mem_image_of_mem b (hV hx),(e x hx' y (hU hy)).mpr hh⟩
  have lb := card_le_card sub
  have vsize : V.card = (P.filter (R A)).card*t := by unfold V; rw [card_product,hu']
  rw [card_image_of_injOn (show Set.InjOn b ↑V from inj.mono hV),vsize] at lb
  have heavy : ε*(L.image b).card < (((L.image b).filter (R C)).card:ℝ) := by
    rw [sz']
    have lt : n < 2*D*((P.filter (R A)).card*t) := calc
      n < P.card*(t+1) := th
      _ ≤ (D*(P.filter (R A)).card)*(2*t) := Nat.mul_le_mul hheavy.le (by omega)
      _ = _ := by ring
    have e' : (n:ℝ) < 2*D*(((P.filter (R A)).card:ℝ)*t) := by exact_mod_cast lt
    apply lt_of_lt_of_le _ (Nat.cast_le.mpr lb)
    push_cast
    linarith only [mul_lt_mul_of_pos_left e' he, mul_le_mul_of_nonneg_right hu
      (show 0 ≤ ((P.filter (R A)).card:ℝ)*t by positivity)]
  obtain ⟨z,hz,hz'⟩ := hn'.2 C heavy
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (hn'.1 hz)
  obtain ⟨hx,hy⟩ := mem_product.mp (hL' hxy)
  exact ⟨x,mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hxy,hz⟩,rfl⟩,(e _ hx _ hy).mp hz'⟩

theorem prescribed_size {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/4) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ P : Finset Space, P.card = n ∧ ∀ N, StrongNet ContinuousBall3.contains ε P N →
        Real.log (1/ε) / Real.log 2 / (32*ε) ≤ N.card) ∧
      (∃ P : Finset Plane, P.card = n ∧ ∀ N, StrongNet ContinuousAxisEllipse2.contains ε P N →
        Real.log (1/ε) / Real.log 2 / (32*ε) ≤ N.card) := by
  obtain ⟨d,h1,h2⟩ := exists_nat_pow_near (x := 1/(2*ε)) (y := (2:ℝ))
    ((le_div_iff₀ (by positivity)).mpr (by linarith)) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity),pow_succ] at h2
  have hd : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at h2
    linarith
  have hl : Real.log (1/ε) / Real.log 2 ≤ (d:ℝ)+3 := by
    have e : 1/ε ≤ (2:ℝ)^(d+2) := by
      rw [div_le_iff₀ he,pow_add]
      linarith
    have h := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at h
    push_cast at h
    exact ((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h).trans (by linarith)
  have hard (k : ℕ) (h : (labels d).card ≤ 2*k) :
      Real.log (1/ε) / Real.log 2 / (32*ε) ≤ k := by
    have hc : 4*((labels d).card:ℝ) = (d+3:ℝ)*2^d := by exact_mod_cast labels_card hd
    have hk : ((labels d).card:ℝ) ≤ 2*k := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_right hk he.le,
      mul_lt_mul_of_pos_right h2 (show 0 < (d:ℝ)+3 by positivity),
      congrArg (fun z : ℝ => z*ε) hc]
  have step {X Y : Type} [Infinite X] {ranges : Y → X → Prop} {G : Y → X → ℝ}
      (seed : Seed ranges G) (cl : Closed ranges G) (n : ℕ) (hn : (labels d).card ≤ n) :
      ∃ P : Finset X, P.card = n ∧ ∀ N, StrongNet ranges ε P N →
        Real.log (1/ε) / Real.log 2 / (32*ε) ≤ N.card := by
    obtain ⟨P,T,sz,ha,lo⟩ := seed d hd
    have hp : P.Nonempty := card_pos.mp (by rw [sz]; exact card_pos.mpr ⟨(0,0,0),by simp⟩)
    obtain ⟨S,hS,hN⟩ := padded cl hp ha (by positivity) lo he (by push_cast; linarith)
      n (by rwa [sz])
    exact ⟨S,hS,fun N h => hard _ (hN N h)⟩
  exact ⟨(labels d).card,fun n hn => ⟨step ball_seed ballModel.closed n hn,
    step planar_seed planarModel.closed n hn⟩⟩

end
end EpsNets3D.Substitution
