import HPTBW.Certificates.Cubic.P3Signed
import HPTBW.Instability.SixthOrder.SixMain
import HPTBW.HigherOrder.Coupling.LeadingExtract
import HPTBW.HigherOrder.Operator.AllOp
import HPTBW.HigherOrder.Discriminant.Discriminant
import HPTBW.HigherOrder.Center.CenterCrossing
import HPTBW.HigherOrder.Center.CenterReflection
import HPTBW.HigherOrder.Morse.MorseGrowth
import HPTBW.P2
import HPTBW.Certificates.Cubic.P3Original
import HPTBW.Instability.SixthOrder.SixBeta
import HPTBW.HigherOrder.Growth.HighOrder
import HPTBW.HigherOrder.Growth.QuarticLaw

set_option pp.proofs false
#check @HPTBW.P3.Secant.slope_lower
#print axioms HPTBW.P3.Secant.slope_lower
#check @HPTBW.P3.Secant.increasing
#print axioms HPTBW.P3.Secant.increasing
#check @HPTBW.CDT.notebook_signed
#print axioms HPTBW.CDT.notebook_signed
#check @HPTBW.CDT.notebook_A29
#print axioms HPTBW.CDT.notebook_A29
#check @HPTBW.CDT.unique_zero
#print axioms HPTBW.CDT.unique_zero
#check @HPTBW.CDT.unique_A29
#print axioms HPTBW.CDT.unique_A29
#check @HPTBW.CDT.unique_notebook
#print axioms HPTBW.CDT.unique_notebook
#check @HPTBW.CDT.notebook_sign
#print axioms HPTBW.CDT.notebook_sign
#check @HPTBW.CDT.isolated_counterexample
#print axioms HPTBW.CDT.isolated_counterexample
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
#check @HPTBW.Six.Detuned.diagonal
#print axioms HPTBW.Six.Detuned.diagonal
#check @HPTBW.Six.eigen_of_det
#print axioms HPTBW.Six.eigen_of_det
#check @HPTBW.Six.realize
#print axioms HPTBW.Six.realize
#check @HPTBW.Six.unstable_root
#print axioms HPTBW.Six.unstable_root
#check @HPTBW.Six.reduction
#print axioms HPTBW.Six.reduction
#check @HPTBW.Six.critical_instability
#print axioms HPTBW.Six.critical_instability
#check @HPTBW.General.Leading.finite_exceptional_depths
#print axioms HPTBW.General.Leading.finite_exceptional_depths
#check @HPTBW.General.Leading.all_gaps
#print axioms HPTBW.General.Leading.all_gaps
#check @HPTBW.General.Leading.coupling_analytic
#print axioms HPTBW.General.Leading.coupling_analytic
#check @HPTBW.General.Leading.physical_eq
#print axioms HPTBW.General.Leading.physical_eq
#check @HPTBW.General.physical_nonzero
#print axioms HPTBW.General.physical_nonzero
#check @HPTBW.General.loc_analytic
#print axioms HPTBW.General.loc_analytic
#check @HPTBW.General.loc_shallow
#print axioms HPTBW.General.loc_shallow
#check @HPTBW.General.loc_correction
#print axioms HPTBW.General.loc_correction
#check @HPTBW.General.slice_limit
#print axioms HPTBW.General.slice_limit
#check @HPTBW.General.slice_nonzero
#print axioms HPTBW.General.slice_nonzero
#check @HPTBW.General.Leading.slice_germ
#print axioms HPTBW.General.Leading.slice_germ
#check @HPTBW.General.highest_jet
#print axioms HPTBW.General.highest_jet
#check @HPTBW.General.Column.first
#print axioms HPTBW.General.Column.first
#check @HPTBW.General.Leading.Path.coupling_jet
#print axioms HPTBW.General.Leading.Path.coupling_jet
#check @HPTBW.General.Leading.Path.coupling_limit
#print axioms HPTBW.General.Leading.Path.coupling_limit
#check @HPTBW.General.Leading.growth_law
#print axioms HPTBW.General.Leading.growth_law
#check @HPTBW.Peak.Form.maximum
#print axioms HPTBW.Peak.Form.maximum
#check @HPTBW.Peak.growth
#print axioms HPTBW.Peak.growth
#check @HPTBW.Peak.generic
#print axioms HPTBW.Peak.generic
#check @HPTBW.AllOp.gap_zero
#print axioms HPTBW.AllOp.gap_zero
#check @HPTBW.AllOp.weighted_gap
#print axioms HPTBW.AllOp.weighted_gap
#check @HPTBW.AllOp.reduction
#print axioms HPTBW.AllOp.reduction
#check @HPTBW.Discriminant.Reduction.expansion
#print axioms HPTBW.Discriminant.Reduction.expansion
#check @HPTBW.Discriminant.Reduction.maximum
#print axioms HPTBW.Discriminant.Reduction.maximum
#check @HPTBW.Center.Crossing.recenter
#print axioms HPTBW.Center.Crossing.recenter
#check @HPTBW.Center.Crossing.normal
#print axioms HPTBW.Center.Crossing.normal
#check @HPTBW.Center.realGerm
#print axioms HPTBW.Center.realGerm
#check @HPTBW.Morse.normal
#print axioms HPTBW.Morse.normal
#check @HPTBW.Physical.any_wavenumber
#print axioms HPTBW.Physical.any_wavenumber
#check @HPTBW.Physical.branch_equivalence
#print axioms HPTBW.Physical.branch_equivalence
#check @HPTBW.Physical.spectrum_iff
#print axioms HPTBW.Physical.spectrum_iff
#check @HPTBW.Physical.spectral_pair
#print axioms HPTBW.Physical.spectral_pair
#check @HPTBW.Physical.p2
#print axioms HPTBW.Physical.p2
#check @HPTBW.Physical.p2_oval
#print axioms HPTBW.Physical.p2_oval
#check @HPTBW.Physical.p2_ellipse
#print axioms HPTBW.Physical.p2_ellipse
#check @HPTBW.Five.critical_instability
#print axioms HPTBW.Five.critical_instability
#check @HPTBW.CDT.square
#print axioms HPTBW.CDT.square
#check @HPTBW.CDT.signed
#print axioms HPTBW.CDT.signed
#check @HPTBW.CDT.original_eq
#print axioms HPTBW.CDT.original_eq
#check @HPTBW.CDT.original_signed
#print axioms HPTBW.CDT.original_signed
#check @HPTBW.CDT.original_sign
#print axioms HPTBW.CDT.original_sign
#check @HPTBW.Center.secants
#print axioms HPTBW.Center.secants
#check @HPTBW.Center.transfer_center
#print axioms HPTBW.Center.transfer_center
#check @HPTBW.Center.Joint.beta_transfer
#print axioms HPTBW.Center.Joint.beta_transfer
#check @HPTBW.Six.match_limit
#print axioms HPTBW.Six.match_limit
#check @HPTBW.AllOp.six_entry
#print axioms HPTBW.AllOp.six_entry
#check @HPTBW.AllOp.six_beta
#print axioms HPTBW.AllOp.six_beta
#check @HPTBW.AllOp.obstruction
#print axioms HPTBW.AllOp.obstruction
#check @HPTBW.AllOp.eigen_of_zero
#print axioms HPTBW.AllOp.eigen_of_zero
#check @HPTBW.AllOp.physical_reduction
#print axioms HPTBW.AllOp.physical_reduction
#check @HPTBW.AllOp.symmetry
#print axioms HPTBW.AllOp.symmetry
#check @HPTBW.AllOp.scalar_iff
#print axioms HPTBW.AllOp.scalar_iff
#check @HPTBW.AllOp.crossing
#print axioms HPTBW.AllOp.crossing
#check @HPTBW.Center.Crossing.attained
#print axioms HPTBW.Center.Crossing.attained
#check @HPTBW.Center.Crossing.maximum
#print axioms HPTBW.Center.Crossing.maximum
#check @HPTBW.AllOp.island
#print axioms HPTBW.AllOp.island
#check @HPTBW.AllOp.physical_peak
#print axioms HPTBW.AllOp.physical_peak
#check @HPTBW.AllOp.physical_rate
#print axioms HPTBW.AllOp.physical_rate
#check @HPTBW.AllOp.beta_limit
#print axioms HPTBW.AllOp.beta_limit
#check @HPTBW.AllOp.law_of_limit
#print axioms HPTBW.AllOp.law_of_limit
#check @HPTBW.AllOp.all_depths
#print axioms HPTBW.AllOp.all_depths
#check @HPTBW.AllOp.general_order
#print axioms HPTBW.AllOp.general_order
#check @HPTBW.AllOp.physical_collision
#print axioms HPTBW.AllOp.physical_collision
#check @HPTBW.AllOp.simultaneous
#print axioms HPTBW.AllOp.simultaneous
#check @HPTBW.AllOp.same_collision
#print axioms HPTBW.AllOp.same_collision
#check @HPTBW.AllOp.quartic_counterexample
#print axioms HPTBW.AllOp.quartic_counterexample
#check @HPTBW.AllOp.sixthRate_eq
#print axioms HPTBW.AllOp.sixthRate_eq
#check @HPTBW.AllOp.GrowthLaw.unique
#print axioms HPTBW.AllOp.GrowthLaw.unique
#check @HPTBW.AllOp.no_positive_quartic
#print axioms HPTBW.AllOp.no_positive_quartic
#print HPTBW.Physical.Stokes
#print HPTBW.Physical.Eigen
#print HPTBW.P3.Secant.window
#print HPTBW.CDT.original
#print HPTBW.AllOp.localGrowth
#print HPTBW.AllOp.frequency
#print HPTBW.AllOp.maximumGrowth
#print HPTBW.AllOp.GrowthLaw
#print HPTBW.AllOp.rate
#print HPTBW.AllOp.exceptional
#print HPTBW.AllOp.coefficient
#print HPTBW.AllOp.Resonance
#print HPTBW.AllOp.sixthRate
#print HPTBW.Six.starA
#print HPTBW.P4.left
#print HPTBW.P4.right
