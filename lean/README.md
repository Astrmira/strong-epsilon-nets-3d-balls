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
| 有限球迹与横截数 | [`exact_continuous_H6_H7_H8_theoremF` 与 `holy_grail_continuous_3d_balls_ladderF`](EpsNets3D.lean) 区分完整输入迹与球内的点子集。下界明确输出避开所有已选样本点的重球。上界给出大小、索引范围、严格递增性和全体连续重球的命中性质。[契约检查](checks/Certificates.lean) 覆盖三点反例与六组输入点无重。 |
| 二胖与一般 c-胖轴平行椭圆弱网及准均匀强网，定理 32.1a | [`all_two_fat_real_weak_net` 与 `all_cfat_real_weak_net`](analysis/EpsNetsAnalysis/Ellipses.lean) 给出全连续族存在性；[`direct_cfat_weak_net_poly_candidates`](analysis/EpsNetsAnalysis/Ellipses.lean) 无需外部候选列表或非构造 `sInf`，直接由输入点集的四点包围盒代理圆盘贪心剥离，输出大小至多 625·M·⌊n/r⌋（M≥1 且 c²≤2ᴹ）且击中全体不可数连续重 c-胖开椭圆的弱网，并给出候选圆盘评估次数上界 M·(⌊n/r⌋+1)·n⁴（未建立实数运算的图灵机位复杂度模型）。[`two_fat_grid625_cell_contained` 与 `quasi_uniform_cfat_strong_net`](analysis/EpsNetsAnalysis/Ellipses.lean) 证明微格整胞内含性质和有条件的强网界。每桶要求半宽 δ 的方盒至多含 κ 个样本；对半径 R≥16δ 的四点代理圆盘及与之共享样本且内部样本跨度至少 R 的重椭圆，须有一个非空微格与样本包围盒的交包含于椭圆。强网大小仍至多 625·κ·M/ε。[正例与强网实例](analysis/EpsNetsAnalysis/LocalSampling.lean) 覆盖任意长水平整数点列的所有阈值（κ=3），也覆盖未重标度的二维整数方格在至多漏一个点的阈值下的情形（κ=9）。同文件的 `squareMesh_large_proxy_round` 验证 65×65 方格、阈值 4224 时存在重代理盘，且每一颗都进入微格分支。 |
| c-胖轴平行开椭圆对偶 ε-网下界，定理 32.1b | [`pach_tardos_lemma_2_1`、`cfat_dual_net_lower_bound_strict` 与 `cfat_dual_net_lower_bound`](analysis/EpsNetsAnalysis/DualEllipses.lean) 完整形式化 Pach–Tardos 引理 2.1（坏兄弟剪枝与四元字母表纤维错排双射）及 Base-32 多尺度护城河平移嵌入，对任意 c≥1 与 0<ε≤1/32 构造非空有限 c-胖开椭圆族 F，证明任意严格或非严格阈值对偶 ε-网 N⊆F 均满足 (1/72)·min(1+ln c, ln(1/ε)) ≤ ε·&#124;N&#124;。 |

## 全尺度桥接

1. [`all_qary_strips_realized_by_3d_ballsF`](EpsNets3D/ProbabilisticLimInf.lean) 对一张数字表先固定二维与三维点集，再同时实现所有前缀与纵区间。三个范围族均给出逐标号的双向判定。输入标号到几何点的映射是单射。
2. [`double_log_with_multiplesF`](EpsNets3D/ProbabilisticLimInf.lean) 重新实例化有限概率定理。把样本量、候选网预算及相应计数参数同时乘以正整数，仍能得到由互异点组成的见证。
3. [`uniform_reciprocal_hard`](analysis/EpsNetsAnalysis/Scales.lean) 让调用者指定实数倒尺度 x。证明选取相邻层并向下取整放大倍数，得到严格关系 n < xr 和系数 p/(p+40)。p 可任意大。调和数和自然对数的比较也在本层证明。
4. [`hard_sample_to_finsets`](analysis/EpsNetsAnalysis/GeometricNets.lean) 将布尔掩码的计数转为有限集合的基数。`self_strong_net` 确保每个正阈值下取极小的域非空。

## 其他定理及其边界

- **定理 14.6 的三维空球边界。** [`all_empty_ball_boundaries_strong_net`](analysis/EpsNetsAnalysis/EmptyBalls.lean) 给定互异实三维点和 ε>0，输出取自输入的网，击中所有内部无样本且边界含至少 εn 个样本点的球。nε³≥9 时网大小至多 3/ε。对任意 η>0，若 nε³η(1+η)≥2(2+η)²，则至多 (2+η)/ε。证明在五维齐次坐标内排除三个不可比球迹的三个公共点，从有限重迹中选极小元，再用 [`k33_finite_ranges`](analysis/EpsNetsAnalysis/Incidence.lean) 双计数。计数上界适用于互不包含的不同迹，强网则覆盖所有重迹。
- **定理 32.2a 的关联计数与四维矩曲线紧常数 8。** [`rich_facets_of_face_data`](analysis/EpsNetsAnalysis/FacetCounts.lean) 针对有限顶点、棱和维面做顶点对双计数，非棱关联总和由逐对条件推出。[`rich_facets_of_affine_supports`](analysis/EpsNetsAnalysis/ExposedFaces.lean) 从实四维的支撑形式和可分离的顶点出发，把棱定义为非负仿射形式恰好切出的顶点对，并证明每一非棱对至多落在两个不可比的支撑迹上；对一般任意四维点集，Euler 关系和脊面入射数仍作为显式前提输入，尚未从任意四维凸包自动导出。与此同时，[`moment4Curve_exposedPairs`、`moment4_unconditional_exposed_facets` 与 `sharp_constant_eight_unconditional`](analysis/EpsNetsAnalysis/ExposedFaces.lean) 对所有 n≥5 在实四维矩曲线 `moment4Curve n` 上**无条件**证明了完整 2-邻接性（`exposedPairs` 等于全体 C(n,2) 对）、构造出 n(n-3)/2 个互不包含的四顶点仿射支撑形式（内部与边界 Gale 四次多项式）、无条件核验了 `rich_facets_of_affine_supports` 的全部几何与四维 Euler 前提并取得等号 4²·f_{≥4} = 8n(n-3)，从而在该仿射支撑迹表述下排除普适常数 C<8（即使放宽至 C·n² 亦不成立）。该签名没有断言所列支撑迹穷尽凸包的全部维面。
- **定理 32.1b 的对偶多尺度构造。** 基础层 [`base32_dual_moat_fatness_and_separationF`](EpsNets3D/FatEllipseWeakNet.lean) 提供代数域上的胖度 32ᵈ 与局部严格分离；分析层 [`DualEllipses.lean`](analysis/EpsNetsAnalysis/DualEllipses.lean) 则打通了 Pach–Tardos 引理 2.1 与实数对数双分支下界 `(1/72)·min(1+ln c, ln(1/ε)) ≤ ε·|N|`。
- **定理 32.4 的几何分离层级与有限 LP。** [几何分离模块](EpsNets3D/GaussianAndSeparations.lean) 中的 12 条正面实现、普适不可实现与最小顶点数定理（其中四点胖椭圆粉碎见证显式使用 c=6/5）已全部纳入 [`checks/Certificates.lean`](checks/Certificates.lean) 的自动公理审计清单。有限证书的满载等式与整数横截集的弱对偶见[证书主定理](EpsNets3D/MainTheorems.lean)。这两组内容各自有独立的签名；不能用有限见证替代未导出的全参数结论。
