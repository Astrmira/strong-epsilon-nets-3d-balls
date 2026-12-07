# 三维球强网的 Lean 4 形式化

工程分为两层。`EpsNets3D` 只使用 Lean 4.36.0 核心库，负责几何实现、有限概率、证书和整数参数。`analysis` 使用锁定版本的 Mathlib，负责实数、有限点集、自然对数和右侧下极限。两层的最终定理使用下表中的符号名。未列出的论断不因工程编译通过而自动获得形式化证明。

## 运行

在 Windows PowerShell 中运行 `./check.ps1`。脚本构建两层、运行证书契约检查并审核列出的定理。若清单缺项，或任何输出的定理依赖标准三项之外的公理（包括证明占位符），脚本会报错。首次运行需要联网取锁定的 Mathlib 及其依赖。只需有限证书且已选好相同版本的工具链时，在本目录运行 `lake build` 和 `lake env lean checks/Certificates.lean` 即可。

两个工程的工具链标识均为 `leanprover/lean4:v4.36.0`。已有同版本本地别名 `local-v4.36.0` 时，脚本会沿用它。两层源码均已采用 Lean 4.36 原生 `module` 模块声明格式，跨层合建无格式迁移警告。

## 主定理的含义

| 论文对象 | 可直接核对的 Lean 结论 |
|---|---|
| 定理 32.2b 的论文原式 | [`manuscript_theorem_32_2b`](analysis/EpsNetsAnalysis.lean) 在非空有限实点集上取最小强网的整数大小，再取最坏点集的上确界 F(ε)，最后乘以 ε/ln ln(1/ε) 并从右取下极限。三个范围族都给出下界 1，采用含点数至少 ε·&#124;P&#124; 的阈值。 |
| 三维有界开球与平面轴平行开椭圆，定理 32.2b | [`real_balls_and_ellipses_liminf`](analysis/EpsNetsAnalysis.lean) 对实数 ε 从正侧趋零取 `Filter.liminf`，下界为 1。归一化极值 `worstNormalizedNet` 对有限输入点集取上确界，对取自输入的强网取下确界，使用自然对数。 |
| 同一定理的平面轴平行矩形 | [`real_rectangles_liminf`](analysis/EpsNetsAnalysis.lean) 对有界开矩形给出同一界。 |
| 全尺度难例 | [`all_small_epsilon_finsets`](analysis/EpsNetsAnalysis.lean) 先给定任意实系数 a < 1，再对每个充分小的实数 ε 构造非空有限点集。任意强网 N 满足 a·ln ln(1/ε) ≤ ε·&#124;N&#124;。重范围的条件为含点数严格大于 ε·&#124;P&#124;，[`real_standard_threshold_liminf`](analysis/EpsNetsAnalysis.lean) 另导出通常的非严格阈值（至少 ε·&#124;P&#124;）下三个范围族的下极限，并显式排除空输入。 |
| 对偶三维有界开球，定理 1.1(2) | [`dualNode_no_three_shattered`、`dualNode_two_shattered`、`dual_3d_balls_set_cover_and_vcdim_two`、`dual_3d_balls_eps_net_lower_bound_strict`、`dual_3d_balls_eps_net_lower_bound` 与 `dual_3d_balls_arbitrary_size_perturbation`](analysis/EpsNetsAnalysis/DualBalls.lean) 端到端实现有理 Cantor–Clifford 环面球极投影有界开球族与有理查询点集 Q⊂ℚ³，完整证明精确对偶 VC 维数 = 2、重查询 Set Cover r/2 整性间隙、0<ε≤1/24 全连续尺度 (1/2560)·ln(1/ε) ≤ ε·&#124;N&#124; 对偶下界以及任意样本容量 n≥m 的同心有理微扰复制。 |
| 有限球迹、空球折叠、无限平移与四面体分解 | [`exact_continuous_H6_H7_H8_theoremF`、`exact_continuous_H9_boundsF` 与 `holy_grail_continuous_3d_balls_ladderF`](EpsNets3D.lean) 及 [`n19r4_empty_balls_exact_tau_7F`、`n25r6_confined_lower_boundF`](EpsNets3D/ExtraCertSoundness.lean) 完整认证七组整数实例（含 5 ≤ H₉ ≤ 6 与 P₁₉,₄ 空外接球从 τ=10 坍缩至 τ_empty=7）。[`universal_r2_ball_bound`、`infinite_translates_54_25_lower_bound`、`quadratic_absorbing_ball_perturbation_identity`、`general_position_ball_tetrahedral_decomposition` 与 `rational_tetrahedral_ball_perturbation`](analysis/EpsNetsAnalysis/TetrahedralAndTranslates.lean) 进一步证明普适 r=2 上界 2−2/N < 2、任意 t≥1 分离平移族 P_t（&#124;P_t&#124;=25t）达成 ε·&#124;N&#124; ≥ 54/25，以及一般位置三维点集开球迹的四面体外接球充要分解与二次项对消有理微扰。[契约检查](checks/Certificates.lean) 覆盖三点反例与七组输入点无重。 |
| 二胖与一般 c-胖轴平行椭圆弱网及准均匀强网，定理 32.1a | [`all_two_fat_real_weak_net` 与 `all_cfat_real_weak_net`](analysis/EpsNetsAnalysis/Ellipses.lean) 给出全连续族存在性；[`direct_cfat_weak_net_poly_candidates`](analysis/EpsNetsAnalysis/Ellipses.lean) 无需外部候选列表或非构造 `sInf`，直接由输入点集的四点包围盒代理圆盘贪心剥离，输出大小至多 625·M·⌊n/r⌋（M≥1 且 c²≤2ᴹ）且击中全体不可数连续重 c-胖开椭圆的弱网，并给出候选圆盘评估次数上界 M·(⌊n/r⌋+1)·n⁴（未建立实数运算的图灵机位复杂度模型）。[`two_fat_grid625_cell_contained` 与 `quasi_uniform_cfat_strong_net`](analysis/EpsNetsAnalysis/Ellipses.lean) 证明微格整胞内含性质和有条件的强网界。每桶要求半宽 δ 的方盒至多含 κ 个样本；对半径 R≥16δ 的四点代理圆盘及与之共享样本且内部样本跨度至少 R 的重椭圆，须有一个非空微格与样本包围盒的交包含于椭圆。强网大小仍至多 625·κ·M/ε。[正例与强网实例](analysis/EpsNetsAnalysis/LocalSampling.lean) 覆盖任意长水平整数点列的所有阈值（κ=3），也覆盖未重标度的二维整数方格在至多漏一个点的阈值下的情形（κ=9）。同文件的 `squareMesh_large_proxy_round` 验证 65×65 方格、阈值 4224 时存在重代理盘，且每一颗都进入微格分支。 |
| c-胖轴平行开椭圆对偶 ε-网下界，定理 32.1b | [`pach_tardos_lemma_2_1`、`cfat_dual_net_lower_bound_strict` 与 `cfat_dual_net_lower_bound`](analysis/EpsNetsAnalysis/DualEllipses.lean) 完整形式化 Pach–Tardos 引理 2.1（坏兄弟剪枝与四元字母表纤维错排双射）及 Base-32 多尺度护城河平移嵌入，对任意 c≥1 与 0<ε≤1/32 构造非空有限 c-胖开椭圆族 F，证明任意严格或非严格阈值对偶 ε-网 N⊆F 均满足 (1/72)·min(1+ln c, ln(1/ε)) ≤ ε·&#124;N&#124;。 |

## 全尺度桥接

1. [`all_qary_strips_realized_by_3d_ballsF`](EpsNets3D/ProbabilisticLimInf.lean) 对一张数字表先固定二维与三维点集，再同时实现所有前缀与纵区间。三个范围族均给出逐标号的双向判定。输入标号到几何点的映射是单射。
2. [`double_log_with_multiplesF`](EpsNets3D/ProbabilisticLimInf.lean) 重新实例化有限概率定理。把样本量、候选网预算及相应计数参数同时乘以正整数，仍能得到由互异点组成的见证。
3. [`uniform_reciprocal_hard`](analysis/EpsNetsAnalysis/Scales.lean) 让调用者指定实数倒尺度 x。证明选取相邻层并向下取整放大倍数，得到严格关系 n < xr 和系数 p/(p+40)。p 可任意大。调和数和自然对数的比较也在本层证明。
4. [`hard_sample_to_finsets`](analysis/EpsNetsAnalysis/GeometricNets.lean) 将布尔掩码的计数转为有限集合的基数。`self_strong_net` 确保每个正阈值下取极小的域非空。

## 其他定理及其边界

- **定理 14.6 的三维空球边界。** [`all_empty_ball_boundaries_strong_net`](analysis/EpsNetsAnalysis/EmptyBalls.lean) 给定互异实三维点和 ε>0，输出取自输入的网，击中所有内部无样本且边界含至少 εn 个样本点的球。nε³≥9 时网大小至多 3/ε。对任意 η>0，若 nε³η(1+η)≥2(2+η)²，则至多 (2+η)/ε。证明在五维齐次坐标内排除三个不可比球迹的三个公共点，从有限重迹中选极小元，再用 [`k33_finite_ranges`](analysis/EpsNetsAnalysis/Incidence.lean) 双计数。计数上界适用于互不包含的不同迹，强网则覆盖所有重迹。
- **定理 32.2a 的无条件四维 Euler 关系、富维面上界与 Gale 穷尽性。** [`unconditional_rich_facets_of_4d_vertices` 与 `unconditional_convexHull_4d_rich_facets`](analysis/EpsNetsAnalysis/Polytope4DEuler.lean) 通过四维超平面排布相对开凸集交错维数和归纳与二维脊面边界斜率极值，从 ℝ⁴ 中**任意**满维有限点集（允许含凸包内部冗余点）**无条件**导出四维 Euler 关系 f₀ − f₁ + f₂ − f₃ = 0、脊面双计数 ∑_F r_F = 2f₂、每面三维 Euler 关系 k_F − e_F + r_F = 2 以及二次富维面上界 ∑_F k_F(k_F−3) ≤ 2n(n−3) 与 #{F : k_F ≥ r} ≤ 2n(n−3)/(s(s−3)) ≤ 8n(n−3)/r²（不再以 Euler 或脊面关系为前提）。[`moment4_complete_gale_exhaustiveness`、`sharp_constant_eight_polytope4D`、`trigMoment4Curve_on_S3_complete_gale`、`no_common_stereographic_pole_on_S3` 与 `trigMoment4Curve_no_common_stereographic_pole`](analysis/EpsNetsAnalysis/MomentCurveS3.lean) 进一步对一切 n≥5 证明多项式四维矩曲线与单位球面 𝕊³ 内接三角矩曲线的全体三维暴露维面**精确穷尽于** n(n−3)/2 个 Gale 四面体迹，并证明 𝕊³ 上不存在任何异于顶点的公共球极投影极点同时位于全部维面闭外球冠之外。
- **定理 32.1b 与定理 1.1(2) 的对偶多尺度构造。** 基础层 [`base32_dual_moat_fatness_and_separationF`](EpsNets3D/FatEllipseWeakNet.lean) 提供代数域上的胖度 32ᵈ 与局部严格分离；分析层 [`DualEllipses.lean`](analysis/EpsNetsAnalysis/DualEllipses.lean) 打通了 Pach–Tardos 引理 2.1 与 c-胖椭圆实数对数双分支下界 `(1/72)·min(1+ln c, ln(1/ε)) ≤ ε·|N|`，[`DualBalls.lean`](analysis/EpsNetsAnalysis/DualBalls.lean) 则打通了三维有界开球对偶族的精确 VCdim = 2、重需求 Set Cover r/2 间隙与全连续尺度单对数下界 `(1/2560)·ln(1/ε) ≤ ε·|N|`。
- **定理 32.4 的几何分离层级与全部 67 条公理审计清单。** [`checks/Certificates.lean`](checks/Certificates.lean)（基础层 19 条）与 [`analysis/checks/Axioms.lean`](analysis/checks/Axioms.lean)（分析层 48 条）由 [`check.ps1`](check.ps1) 自动核对，总计 **67 条输出定理**全部仅依赖标准经典公理 `propext`、`Classical.choice`、`Quot.sound`。唯一计算模型边界在于 `direct_cfat_weak_net_poly_candidates` 形式化的是确定性纯函数的候选代理圆盘评估次数上界 M·(⌊n/r⌋+1)·n⁴，未建立实数算术的图灵机位复杂度模型。

- [统一鞍面提升](analysis/EpsNetsAnalysis/UniformSaddle.lean) 对任意避开边界的有限实点集与有限轴平行椭圆族给出共同的正有理尺度，保持全部关联。有理输入时，提升点、球心与半径平方均为有理数。
- [25 点球迹清单](EpsNets3D/BallInventory.lean) 认证 838 个互异的六点迹，逐球检查完整交集及开板条约束。横截数下界只用其中 780 个；全部可能迹的穷尽性另由分仓的整数枚举复核。
