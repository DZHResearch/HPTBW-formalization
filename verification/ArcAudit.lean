import HPTBW.HigherOrder.Isola.ArcSolvability
import HPTBW.MovingNeutral
import HPTBW.ExceptionalIsland
import HPTBW.Certificates.Cubic.P3Original

#print HPTBW.General.rows
#print HPTBW.General.force
#print HPTBW.Physical.Stokes
#print HPTBW.Physical.Equation8
#print HPTBW.Physical.Domain
#print HPTBW.Physical.Tangent
#print HPTBW.Physical.Bloch
#print HPTBW.Physical.Eigen
#print HPTBW.Physical.MatrixEigen
#print HPTBW.AllOp.frequency
#print HPTBW.AllOp.localGrowth
#print HPTBW.AllOp.GrowthLaw
#print HPTBW.AllOp.Resonance
#print HPTBW.AllOp.exceptional
#print HPTBW.Arc.Pair
#print HPTBW.Arc.fibre
#print HPTBW.Arc.matrix
#print HPTBW.Arc.Window
#print HPTBW.Arc.graph
#print HPTBW.Arc.Loop
#print HPTBW.Arc.Simple
#print HPTBW.Arc.Isola
#print HPTBW.P4.left
#print HPTBW.P4.right

#check @HPTBW.P4.critical_sixth
#print axioms HPTBW.P4.critical_sixth
#check @HPTBW.Six.fixed_depth
#print axioms HPTBW.Six.fixed_depth
#check @HPTBW.Six.jac_ne
#print axioms HPTBW.Six.jac_ne
#check @HPTBW.Six.second
#print axioms HPTBW.Six.second
#check @HPTBW.Six.fourth
#print axioms HPTBW.Six.fourth
#check @HPTBW.Six.sixth
#print axioms HPTBW.Six.sixth
#check @HPTBW.Six.offdiag
#print axioms HPTBW.Six.offdiag
#check @HPTBW.Six.centered
#print axioms HPTBW.Six.centered
#check @HPTBW.Six.eigen_of_det
#print axioms HPTBW.Six.eigen_of_det
#check @HPTBW.Six.reduction
#print axioms HPTBW.Six.reduction
#check @HPTBW.Six.critical_instability
#print axioms HPTBW.Six.critical_instability
#check @HPTBW.General.Leading.finite_exceptional_depths
#print axioms HPTBW.General.Leading.finite_exceptional_depths
#check @HPTBW.General.highest_jet
#print axioms HPTBW.General.highest_jet
#check @HPTBW.General.Column.first
#print axioms HPTBW.General.Column.first
#check @HPTBW.AllOp.reduction
#print axioms HPTBW.AllOp.reduction
#check @HPTBW.AllOp.physical_reduction
#print axioms HPTBW.AllOp.physical_reduction
#check @HPTBW.AllOp.symmetry
#print axioms HPTBW.AllOp.symmetry
#check @HPTBW.AllOp.scalar_iff
#print axioms HPTBW.AllOp.scalar_iff
#check @HPTBW.AllOp.crossing
#print axioms HPTBW.AllOp.crossing
#check @HPTBW.Center.Crossing.recenter
#print axioms HPTBW.Center.Crossing.recenter
#check @HPTBW.Center.Crossing.normal
#print axioms HPTBW.Center.Crossing.normal
#check @HPTBW.Discriminant.Reduction.expansion
#print axioms HPTBW.Discriminant.Reduction.expansion
#check @HPTBW.AllOp.beta_limit
#print axioms HPTBW.AllOp.beta_limit
#check @HPTBW.AllOp.six_beta
#print axioms HPTBW.AllOp.six_beta
#check @HPTBW.AllOp.physical_peak
#print axioms HPTBW.AllOp.physical_peak
#check @HPTBW.AllOp.physical_rate
#print axioms HPTBW.AllOp.physical_rate
#check @HPTBW.AllOp.general_order
#print axioms HPTBW.AllOp.general_order
#check @HPTBW.AllOp.physical_collision
#print axioms HPTBW.AllOp.physical_collision
#check @HPTBW.AllOp.quartic_counterexample
#print axioms HPTBW.AllOp.quartic_counterexample
#check @HPTBW.AllOp.no_positive_quartic
#print axioms HPTBW.AllOp.no_positive_quartic
#check @HPTBW.Arc.axis
#print axioms HPTBW.Arc.axis
#check @HPTBW.Arc.Axis.levels
#print axioms HPTBW.Arc.Axis.levels
#check @HPTBW.Arc.Axis.edge_limit
#print axioms HPTBW.Arc.Axis.edge_limit
#check @HPTBW.Arc.Axis.band
#print axioms HPTBW.Arc.Axis.band
#check @HPTBW.Arc.Division.local_quotient
#print axioms HPTBW.Arc.Division.local_quotient
#check @HPTBW.Arc.divided
#print axioms HPTBW.Arc.divided
#check @HPTBW.Arc.unique
#print axioms HPTBW.Arc.unique
#check @HPTBW.Arc.direction
#print axioms HPTBW.Arc.direction
#check @HPTBW.Arc.mixed
#print axioms HPTBW.Arc.mixed
#check @HPTBW.Arc.branches
#print axioms HPTBW.Arc.branches
#check @HPTBW.Arc.simple
#print axioms HPTBW.Arc.simple
#check @HPTBW.Arc.chart
#print axioms HPTBW.Arc.chart
#check @HPTBW.Arc.windows
#print axioms HPTBW.Arc.windows
#check @HPTBW.Arc.Window.loop
#print axioms HPTBW.Arc.Window.loop
#check @HPTBW.Arc.matching
#print axioms HPTBW.Arc.matching
#check @HPTBW.Arc.of_limit
#print axioms HPTBW.Arc.of_limit
#check @HPTBW.AllOp.slope_sum
#print axioms HPTBW.AllOp.slope_sum
#check @HPTBW.AllOp.arcs
#print axioms HPTBW.AllOp.arcs
#check @HPTBW.AllOp.six_arcs
#print axioms HPTBW.AllOp.six_arcs
#check @HPTBW.AllOp.general_isola
#print axioms HPTBW.AllOp.general_isola
#check @HPTBW.AllOp.sixth_isola
#print axioms HPTBW.AllOp.sixth_isola
#check @HPTBW.AllOp.fifth_isola
#print axioms HPTBW.AllOp.fifth_isola
#check @HPTBW.AllOp.isolated_fifth_isola
#print axioms HPTBW.AllOp.isolated_fifth_isola
#check @HPTBW.AllOp.fifth_measured
#print axioms HPTBW.AllOp.fifth_measured
#check @HPTBW.AllOp.sixth_measured
#print axioms HPTBW.AllOp.sixth_measured
#check @HPTBW.AllOp.three_beta
#print axioms HPTBW.AllOp.three_beta
#check @HPTBW.AllOp.five_beta
#print axioms HPTBW.AllOp.five_beta
#check @HPTBW.AllOp.beta_parity
#print axioms HPTBW.AllOp.beta_parity
#check @HPTBW.AllOp.exceptional_isola
#print axioms HPTBW.AllOp.exceptional_isola
#check @HPTBW.Degenerate.even_order
#print axioms HPTBW.Degenerate.even_order
#check @HPTBW.P3.cubic_slope
#print axioms HPTBW.P3.cubic_slope
#check @HPTBW.Depth.rop_an
#print axioms HPTBW.Depth.rop_an
#check @HPTBW.Depth.tangent_an
#print axioms HPTBW.Depth.tangent_an
#check @HPTBW.Depth.joint_fixed_wave
#print axioms HPTBW.Depth.joint_fixed_wave
#check @HPTBW.Depth.kernel_iff
#print axioms HPTBW.Depth.kernel_iff
#check @HPTBW.Depth.joint_third
#print axioms HPTBW.Depth.joint_third
#check @HPTBW.AllOp.critical_drift
#print axioms HPTBW.AllOp.critical_drift
#check @HPTBW.Depth.moving_zero
#print axioms HPTBW.Depth.moving_zero
#check @HPTBW.Depth.moving_neutral
#print axioms HPTBW.Depth.moving_neutral
#check @HPTBW.General.eliminate
#print axioms HPTBW.General.eliminate
#check @HPTBW.General.internal
#print axioms HPTBW.General.internal
#check @HPTBW.General.last_gap
#print axioms HPTBW.General.last_gap
#check @HPTBW.General.compatibility
#print axioms HPTBW.General.compatibility
#check @HPTBW.General.perturbation
#print axioms HPTBW.General.perturbation
#check @HPTBW.General.operator_test
#print axioms HPTBW.General.operator_test
#check @HPTBW.General.fourth_compatible
#print axioms HPTBW.General.fourth_compatible
