module

public import EpsNets3D
public import EpsNets3D.BallInventory

open EpsNets3D

#print axioms n25r6_inventory_838

-- 三点均在球内；只记录两端点的旧式证书必须被拒绝。
example : isValidHeavyBall [((-1),0,0),(0,0,0),(1,0,0)] 2 [0,2] (1,0,0,0,4) = false := by decide
example : isValidHeavyBall [((-1),0,0),(0,0,0),(1,0,0)] 2 [0,1,2] (1,0,0,0,4) = true := by decide

-- 七个实例中索引不同正好等价于样本点不同。
example : n6r3_pts.Nodup ∧ n7r3_pts.Nodup ∧ n8r3_pts.Nodup ∧ n9r3_pts.Nodup ∧
    n19r4_pts.Nodup ∧ n28r5_pts.Nodup ∧ n25r6_pts.Nodup := by decide

#print axioms exact_continuous_H6_H7_H8_theoremF
#print axioms exact_continuous_H9_boundsF
#print axioms holy_grail_continuous_3d_balls_ladderF
#print axioms n19r4_empty_balls_exact_tau_7F
#print axioms n25r6_confined_lower_boundF
#print axioms double_log_with_multiplesF

-- 定理 32.4：四大坐标无关严格分离层级与最小顶点数紧致性定理的自动公理审计
#print axioms universal_no_4pts_shattered_by_disksF
#print axioms exists_4pts_shattered_by_6_5_fat_ellipsesF
#print axioms universal_3pts_disk_eq_axis_ellipseF
#print axioms universal_no_5pts_shattered_by_axis_ellipsesF
#print axioms universal_no_5pts_realizes_H5_le3_by_axis_ellipsesF
#print axioms exists_5pts_in_F3_realizing_H5_le3_by_3d_ballsF
#print axioms universal_no_5pts_shattered_by_3d_ballsF
#print axioms exists_5pts_on_unit_S3_shattered_by_capsF
#print axioms exists_4pts_in_F3_shattered_by_3d_ballsF
#print axioms edge25_card_exact_25
#print axioms universal_no_6pts_on_S3_realizes_E25F
#print axioms exists_6pts_in_F4_realizing_E25_by_halfspacesF
