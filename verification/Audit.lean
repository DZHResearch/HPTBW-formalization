import HPTBW.Physical
import HPTBW.ExceptionalIsland
import HPTBW.MovingZero

open HPTBW HPTBW.Paper


#print HPTBW.Paper.Stokes
#print HPTBW.Paper.Branch
#print HPTBW.Paper.Steady
#print HPTBW.Paper.SmoothEven
#print HPTBW.Paper.small
#print HPTBW.Paper.symbol
#print HPTBW.Paper.Ω
#print HPTBW.Paper.ω
#print HPTBW.Paper.c₀
#print HPTBW.Paper.Zone
#print HPTBW.Paper.Collision
#print HPTBW.Paper.H1
#print HPTBW.Paper.conv
#print HPTBW.Paper.cross
#print HPTBW.Paper.linearized
#print HPTBW.Paper.Eigen
#print HPTBW.Paper.Instability
#print HPTBW.Paper.P1
#print HPTBW.Paper.p1
#print HPTBW.F
#print HPTBW.wave
#print HPTBW.Paper.scale
#print HPTBW.Paper.growth
#print HPTBW.Paper.freq
#print HPTBW.Paper.shift

#check @HPTBW.Paper.p1
#check @HPTBW.Paper.explicit_growth
#check @HPTBW.Paper.spectral_pair
#check @HPTBW.Paper.any_wavenumber

example : ∀ α : ℝ, 0 < α → (∃ S, Branch α S) ∧
    ∀ S, Branch α S → Instability α S := HPTBW.Paper.p1

#print axioms HPTBW.Paper.existence
#print axioms HPTBW.Paper.local_unique
#print axioms HPTBW.Paper.extend
#print axioms HPTBW.Paper.full_pencil
#print axioms HPTBW.Paper.FullPencil.chart
#print axioms HPTBW.Paper.FullPencil.correction
#print axioms HPTBW.Paper.FullPencil.direct
#print axioms HPTBW.Paper.via_modes
#print axioms HPTBW.Paper.FullPencil.indirect_rows
#print axioms HPTBW.Paper.germ_blocks
#print axioms HPTBW.Paper.of_germ_blocks
#print axioms HPTBW.Paper.p1
#print axioms HPTBW.Paper.explicit_growth
#print axioms HPTBW.Paper.analytic_pencil
#print axioms HPTBW.Paper.realized_columns
#print axioms HPTBW.Paper.FullPencil.analytic_det
#print axioms HPTBW.analyticRoot_slice
#print axioms HPTBW.Blocks.analytic_split
#print axioms HPTBW.Paper.flip_eigen
#print axioms HPTBW.PencilData.det_of_kernel
#print axioms HPTBW.Paper.FullPencil.det_of_emit
#print axioms HPTBW.Paper.FullPencil.even_curve
#print axioms HPTBW.Paper.even_quadratic
#print axioms HPTBW.Paper.fourth_bound
#print axioms HPTBW.Paper.Eigen.mirror
#print axioms HPTBW.Paper.spectral_pair
#print axioms HPTBW.physical_signs
#print axioms HPTBW.uniform_gap
#print axioms HPTBW.Paper.collision
#print axioms HPTBW.Paper.any_wavenumber

#print HPTBW.Physical.T
#print HPTBW.Physical.Circle
#print HPTBW.Physical.Fn
#print HPTBW.Physical.L
#print HPTBW.Physical.cf
#print HPTBW.Physical.emb
#print HPTBW.Physical.D
#print HPTBW.Physical.Smooth
#print HPTBW.Physical.RealEven
#print HPTBW.Physical.WeakD
#print HPTBW.Physical.Sob
#print HPTBW.Physical.Domain
#print HPTBW.Physical.Family
#print HPTBW.Physical.K
#print HPTBW.Physical.ksym
#print HPTBW.Physical.shiftedK
#print HPTBW.Physical.flux₁
#print HPTBW.Physical.flux₂
#print HPTBW.Physical.Equation8
#print HPTBW.Physical.Stokes
#print HPTBW.Physical.Match
#print HPTBW.Physical.Tangent
#print HPTBW.Physical.Bloch
#print HPTBW.Physical.Eigen
#print HPTBW.Physical.Evolves
#print HPTBW.Physical.Growing
#print HPTBW.Physical.Mode

#check @HPTBW.Physical.cf_syn
#check @HPTBW.Physical.cf_inj
#check @HPTBW.Physical.D.cf_eq
#check @HPTBW.Physical.D_mode
#check @HPTBW.Physical.product_sum
#check @HPTBW.Physical.realEven_iff
#check @HPTBW.Physical.sob_abs
#check @HPTBW.Physical.sob_bound
#check @HPTBW.Physical.smooth_iff
#check @HPTBW.Physical.weak_iff
#check @HPTBW.Physical.weak_parseval
#check @HPTBW.Physical.realize_L
#check @HPTBW.Physical.sobolev_L_iff
#check @HPTBW.Physical.sobolev_iff
#check @HPTBW.Physical.continuous_rep
#check @HPTBW.Physical.disp_cf
#check @HPTBW.Physical.K_cf
#check @HPTBW.Physical.small_cf
#check @HPTBW.Physical.variations
#check @HPTBW.Physical.bloch_rule
#check @HPTBW.Physical.bloch_iff
#check @HPTBW.Physical.pair_H1
#check @HPTBW.Physical.pair_surj
#check @HPTBW.Physical.pair_ne
#check @HPTBW.Physical.pair_iff
#check @HPTBW.Physical.eigen_iff
#check @HPTBW.Physical.smooth_match
#check @HPTBW.Physical.steady_iff
#check @HPTBW.Physical.to_fourier
#check @HPTBW.Physical.from_fourier
#check @HPTBW.Physical.roundtrip
#check @HPTBW.Physical.roundtrip_coeff
#check @HPTBW.Physical.shifted_zero
#check @HPTBW.Physical.shifted_deriv
#check @HPTBW.Physical.phase_mode
#check @HPTBW.Physical.bloch_symbol
#check @HPTBW.Physical.rest_iff
#check @HPTBW.Physical.stationary_iff
#check @HPTBW.Physical.tangent_iff
#check @HPTBW.Physical.tangent_eigen_iff
#check @HPTBW.Physical.spectrum_iff
#check @HPTBW.Physical.K_deriv
#check @HPTBW.Physical.equation8_iff
#check @HPTBW.Physical.stokes_iff
#check @HPTBW.Physical.branch_equivalence
#check @HPTBW.Physical.flat
#check @HPTBW.Physical.mode_exists
#check @HPTBW.Physical.collision_modes
#check @HPTBW.Physical.amp_norm
#check @HPTBW.Physical.Eigen.evolves
#check @HPTBW.Physical.any_wavenumber
#check @HPTBW.Physical.spectral_pair

#print axioms HPTBW.Physical.cf_syn
#print axioms HPTBW.Physical.cf_inj
#print axioms HPTBW.Physical.D.cf_eq
#print axioms HPTBW.Physical.D_mode
#print axioms HPTBW.Physical.product_sum
#print axioms HPTBW.Physical.realEven_iff
#print axioms HPTBW.Physical.sob_abs
#print axioms HPTBW.Physical.sob_bound
#print axioms HPTBW.Physical.smooth_iff
#print axioms HPTBW.Physical.weak_iff
#print axioms HPTBW.Physical.weak_parseval
#print axioms HPTBW.Physical.realize_L
#print axioms HPTBW.Physical.sobolev_L_iff
#print axioms HPTBW.Physical.sobolev_iff
#print axioms HPTBW.Physical.continuous_rep
#print axioms HPTBW.Physical.disp_cf
#print axioms HPTBW.Physical.K_cf
#print axioms HPTBW.Physical.small_cf
#print axioms HPTBW.Physical.variations
#print axioms HPTBW.Physical.bloch_rule
#print axioms HPTBW.Physical.bloch_iff
#print axioms HPTBW.Physical.pair_H1
#print axioms HPTBW.Physical.pair_surj
#print axioms HPTBW.Physical.pair_ne
#print axioms HPTBW.Physical.pair_iff
#print axioms HPTBW.Physical.eigen_iff
#print axioms HPTBW.Physical.smooth_match
#print axioms HPTBW.Physical.steady_iff
#print axioms HPTBW.Physical.to_fourier
#print axioms HPTBW.Physical.from_fourier
#print axioms HPTBW.Physical.roundtrip
#print axioms HPTBW.Physical.roundtrip_coeff
#print axioms HPTBW.Physical.shifted_zero
#print axioms HPTBW.Physical.shifted_deriv
#print axioms HPTBW.Physical.phase_mode
#print axioms HPTBW.Physical.bloch_symbol
#print axioms HPTBW.Physical.rest_iff
#print axioms HPTBW.Physical.stationary_iff
#print axioms HPTBW.Physical.tangent_iff
#print axioms HPTBW.Physical.tangent_eigen_iff
#print axioms HPTBW.Physical.spectrum_iff
#print axioms HPTBW.Physical.K_deriv
#print axioms HPTBW.Physical.equation8_iff
#print axioms HPTBW.Physical.stokes_iff
#print axioms HPTBW.Physical.branch_equivalence
#print axioms HPTBW.Physical.flat
#print axioms HPTBW.Physical.mode_exists
#print axioms HPTBW.Physical.collision_modes
#print axioms HPTBW.Physical.amp_norm
#print axioms HPTBW.Physical.Eigen.evolves
#print axioms HPTBW.Physical.any_wavenumber
#print axioms HPTBW.Physical.spectral_pair

#print HPTBW.Physical.timesL
#print HPTBW.Physical.action
#print HPTBW.Physical.MatrixEigen
#check @HPTBW.Physical.action_iff
#check @HPTBW.Physical.matrix_iff
#print axioms HPTBW.Physical.product_rule
#print axioms HPTBW.Physical.output_injective
#print axioms HPTBW.Physical.action_fourier
#print axioms HPTBW.Physical.action_iff
#print axioms HPTBW.Physical.matrix_iff

#print axioms HPTBW.AllOp.fifth_isola
#print axioms HPTBW.AllOp.isolated_fifth_isola
#print axioms HPTBW.AllOp.fifth_measured
#print axioms HPTBW.AllOp.sixth_measured
#print axioms HPTBW.AllOp.three_beta
#print axioms HPTBW.AllOp.five_beta
#print axioms HPTBW.AllOp.beta_parity
#print axioms HPTBW.AllOp.exceptional_isola
#print axioms HPTBW.Degenerate.even_order
#print axioms HPTBW.P3.cubic_slope
#print axioms HPTBW.Depth.rop_an
#print axioms HPTBW.Depth.tangent_an
#print axioms HPTBW.Depth.joint_fixed_wave
#print axioms HPTBW.Depth.kernel_iff
#print axioms HPTBW.Depth.joint_third
#print axioms HPTBW.AllOp.critical_drift
#print axioms HPTBW.Depth.moving_zero
