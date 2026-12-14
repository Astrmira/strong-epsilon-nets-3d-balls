module

public import EpsNetsAnalysis
open EpsNets3D

#print axioms BinaryGrid.labels_card
#print axioms BinaryGrid.paths_cover
#print axioms BinaryGrid.separated
#print axioms BinaryGrid.Represents.bound
#print axioms BinaryGrid.choose_depth
#print axioms BinaryGrid.Z_bound
#print axioms BinaryGrid.margins
#print axioms BinaryGrid.triangle_iff
#print axioms BinaryGrid.ellipse_signs
#print axioms BinaryGrid.ellipse_iff
#print axioms BinaryGrid.cap_identity
#print axioms BinaryGrid.cap_restricted
#print axioms BinaryGrid.tangent_unique
#print axioms BinaryGrid.uniform_scale
#print axioms BinaryGrid.ball_signs
#print axioms BinaryGrid.ball_rep
#print axioms BinaryGrid.Represents.vc_two
#print axioms BinaryGrid.Represents.witness
#print axioms BinaryGrid.primal_logarithmic
#print axioms BinaryGrid.Hard.standard
#print axioms primal_logarithmic_extremal
#print axioms SampleBound.total_hits
#print axioms SampleBound.many_pairs
#print axioms SampleBound.few_pairs
#print axioms SampleBound.trace_growth_to_net
#print axioms SampleBound.LinearTest.vc
#print axioms SampleBound.Growth.net
#print axioms SampleBound.balls
#print axioms SampleBound.ellipses
#print axioms SampleBound.triangles
#print axioms SampleBound.trimmed
#print axioms primal_tight_logarithmic
#print axioms BinaryGrid.Bits.numerator
#print axioms BinaryGrid.planar_bits
#print axioms BinaryGrid.fine_safe
#print axioms BinaryGrid.rational_grid
#print axioms BinaryGrid.rational_hard

-- 下面核对门槛的取整、样本和查询的量词、几何谓词及所依赖的公理。
open EpsNets3D.Transversals

#print StrongProfile.target
#print StrongProfile.Sharp
#print StrongProfile.Window
#print Profile.Family
#print Switch.tableSum
#check Switch.Dense.switch_estimate
#check Switch.Sparse.switch_estimate
#check StrongProfile.open_iff
#check StrongProfile.balls
#check StrongProfile.ellipses
#check StrongProfile.unit_balls
#check StrongProfile.tangent_ellipses
#check StrongProfile.leading_limit
#check StrongProfile.strict_lower
#check StrongProfile.critical_limit

#print axioms Shallow.balls
#print axioms Shallow.ellipses
#print axioms Profile.uniform
#print axioms Switch.Stage.moments
#print axioms Switch.all_inputs
#print axioms Switch.Dense.switch_estimate
#print axioms Switch.Sparse.switch_estimate
#print axioms Profile.open_family
#print axioms Profile.quadrant_family
#print axioms Profile.ellipse_family
#print axioms Profile.threshold_profile
#print axioms Profile.common_sample
#print axioms StrongProfile.triple_injective
#print axioms StrongProfile.open_iff
#print axioms StrongProfile.open_ball_family
#print axioms StrongProfile.coefficient_one
#print axioms StrongProfile.balls
#print axioms StrongProfile.ellipses
#print axioms StrongProfile.unit_balls
#print axioms StrongProfile.tangent_ellipses
#print axioms StrongProfile.leading_limit
#print axioms StrongProfile.strict_lower
#print axioms StrongProfile.critical_limit
