module

@[expose] public section

namespace EpsNets3D

/-- 连续空间 F³ 中的有界开球（允许任意无理球心坐标与任意正实数半径平方） -/
structure ContinuousBall3 (F : Type) [Lean.Grind.Field F] [LT F] where
  cx : F
  cy : F
  cz : F
  rSq : F
  rSq_pos : (0 : F) < rSq

/-- 连续点 p ∈ F³ 位于开球内部 -/
def ContinuousBall3.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (B : ContinuousBall3 F) (p : F × F × F) : Prop :=
  (p.1 - B.cx) * (p.1 - B.cx) + (p.2.1 - B.cy) * (p.2.1 - B.cy) + (p.2.2 - B.cz) * (p.2.2 - B.cz) < B.rSq

/-- 平面连续轴平行开椭圆 `E_axis(F)`：`al * (x - cx)² + bt * (y - cy)² < rSq`（`al > 0, bt > 0, rSq > 0`） -/
structure ContinuousAxisEllipse2 (F : Type) [Lean.Grind.Field F] [LT F] where
  al : F
  bt : F
  cx : F
  cy : F
  rSq : F
  al_pos : (0 : F) < al
  bt_pos : (0 : F) < bt
  rSq_pos : (0 : F) < rSq

def ContinuousAxisEllipse2.contains {F : Type} [Lean.Grind.Field F] [LT F]
    (E : ContinuousAxisEllipse2 F) (p : F × F) : Prop :=
  E.al * ((p.1 - E.cx) * (p.1 - E.cx)) + E.bt * ((p.2 - E.cy) * (p.2 - E.cy)) < E.rSq

end EpsNets3D
