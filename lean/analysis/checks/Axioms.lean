module

public import EpsNetsAnalysis
open EpsNets3D
-- 统一鞍面尺度与有理参数的实数解释。
#print axioms uniform_saddle_lift
#print axioms uniform_saddle_rational_parameters
#print axioms manuscript_theorem_32_2b
#print axioms all_small_epsilon_finsets
#print axioms real_balls_and_ellipses_liminf
#print axioms real_rectangles_liminf
#print axioms real_standard_threshold_liminf
#print axioms all_cfat_real_weak_net
#print axioms k33_finite_ranges
#print axioms maximal_empty_traces_k33
#print axioms all_empty_ball_boundaries_strong_net
#print axioms rich_facets_of_face_data
#print axioms rich_facets_of_affine_supports
#print axioms consecutive_pairs_support
#print axioms pach_tardos_lemma_2_1
#print axioms cfat_dual_net_lower_bound_strict
#print axioms cfat_dual_net_lower_bound
#print axioms direct_cfat_weak_net_poly_candidates
#print axioms two_fat_grid625_cell_contained
#print axioms quasi_uniform_cfat_strong_net
#print axioms moment4Curve_exposedPairs
#print axioms moment4_unconditional_exposed_facets
#print axioms sharp_constant_eight_unconditional

-- 同时审计局部条件的正例及其在最终强网定理中的实例。
#print axioms horizontalMesh_card
#print axioms horizontalMesh_quasi_uniform
#print axioms horizontalMesh_strong_net
#print axioms squareMesh_card
#print axioms squareMesh_quasi_uniform
#print axioms squareMesh_disk_strong_net
#print axioms squareMesh_large_proxy_round

-- 无条件四维多胞体 Euler / 脊面双计数、Gale 维面穷尽性、S³ 三角矩曲线与公共球极投影极点障碍
#print axioms unconditional_rich_facets_of_4d_vertices
#print axioms unconditional_convexHull_4d_rich_facets
#print axioms moment4_complete_gale_exhaustiveness
#print axioms sharp_constant_eight_polytope4D
#print axioms trigMoment4Curve_on_S3_complete_gale
#print axioms no_common_stereographic_pole_on_S3
#print axioms trigMoment4Curve_no_common_stereographic_pole

-- 对偶三维有界开球：有理 Cantor–Clifford 球极实现、精确 VCdim = 2、Set Cover 间隙、全尺度对偶下界与任意容量微扰
#print axioms dualNode_no_three_shattered
#print axioms dualNode_two_shattered
#print axioms dual_3d_balls_set_cover_and_vcdim_two
#print axioms dual_3d_balls_eps_net_lower_bound_strict
#print axioms dual_3d_balls_eps_net_lower_bound
#print axioms dual_3d_balls_arbitrary_size_perturbation

-- 普适 r = 2 上界、无限平移 54/25 下界、一般位置四面体外接球完全分解与二次项对消有理微扰
#print axioms universal_r2_ball_bound
#print axioms infinite_translates_54_25_lower_bound
#print axioms quadratic_absorbing_ball_perturbation_identity
#print axioms general_position_ball_tetrahedral_decomposition
#print axioms rational_tetrahedral_ball_perturbation
