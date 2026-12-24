import HPTBW.Instability.Quintic.FiveMain
open HPTBW HPTBW.Five
#print starA
#print P3.left
#print P3.right
#print P3.Third
#print P3.product
#print P3.amplitude
#print center
#print tuned
#print cStar
#print dx
#print dw
#print mu
#print centerFreq
#print rate
#print Both
#print Match5
#print Detuned
#print Col
#print determinant
#print Realizes
#print Physical.Stokes
#print Physical.Equation8
#print Physical.action
#print Physical.MatrixEigen
#print Physical.Eigen
#print Physical.Domain
#print Physical.Tangent
#print Physical.Bloch
#check @offdiag
#check @second
#check @fourth
#check @reduction
#check @critical_instability
#print axioms HPTBW.P3.critical_fifth
#print axioms HPTBW.Physical.matrix_iff
#print axioms HPTBW.Physical.spectrum_iff
#print axioms HPTBW.Physical.branch_equivalence
#print axioms HPTBW.Five.toU
#print axioms HPTBW.Five.eta11
#print axioms HPTBW.Five.eta31
#print axioms HPTBW.Five.vel11
#print axioms HPTBW.Five.idc0L2i0
#print axioms HPTBW.Five.idc3L2i3
#print axioms HPTBW.Five.idc0h1im1
#print axioms HPTBW.Five.idc0h1i1
#print axioms HPTBW.Five.idc0h2i2
#print axioms HPTBW.Five.idc0L3i3
#print axioms HPTBW.Five.eqc0h0i0
#print axioms HPTBW.Five.eqc0r0i0
#print axioms HPTBW.Five.eqc0L0i0
#print axioms HPTBW.Five.eqc0h1im1
#print axioms HPTBW.Five.eqc0r1im1
#print axioms HPTBW.Five.eqc0h1i1
#print axioms HPTBW.Five.eqc0r1i1
#print axioms HPTBW.Five.eqc0h2im2
#print axioms HPTBW.Five.eqc0r2im2
#print axioms HPTBW.Five.eqc0h2i0
#print axioms HPTBW.Five.eqc0r2i0
#print axioms HPTBW.Five.eqc0L2i0
#print axioms HPTBW.Five.eqc0h2i2
#print axioms HPTBW.Five.eqc0r2i2
#print axioms HPTBW.Five.eqc0h3im1
#print axioms HPTBW.Five.eqc0r3im1
#print axioms HPTBW.Five.eqc0h3i1
#print axioms HPTBW.Five.eqc0r3i1
#print axioms HPTBW.Five.eqc0h3i3
#print axioms HPTBW.Five.eqc0r3i3
#print axioms HPTBW.Five.eqc0L3i3
#print axioms HPTBW.Five.eqc0h4i2
#print axioms HPTBW.Five.eqc0r4i2
#print axioms HPTBW.Five.eqc0h4i4
#print axioms HPTBW.Five.eqc0r4i4
#print axioms HPTBW.Five.eqc0L4i0
#print axioms HPTBW.Five.eqc0L5i3
#print axioms HPTBW.Five.eqc0L5i0
#print axioms HPTBW.Five.eqc3h0i3
#print axioms HPTBW.Five.eqc3r0i3
#print axioms HPTBW.Five.eqc3L0i3
#print axioms HPTBW.Five.eqc3h1i2
#print axioms HPTBW.Five.eqc3r1i2
#print axioms HPTBW.Five.eqc3h1i4
#print axioms HPTBW.Five.eqc3r1i4
#print axioms HPTBW.Five.eqc3h2i1
#print axioms HPTBW.Five.eqc3r2i1
#print axioms HPTBW.Five.eqc3h2i3
#print axioms HPTBW.Five.eqc3r2i3
#print axioms HPTBW.Five.eqc3L2i3
#print axioms HPTBW.Five.eqc3h2i5
#print axioms HPTBW.Five.eqc3r2i5
#print axioms HPTBW.Five.eqc3h3i2
#print axioms HPTBW.Five.eqc3r3i2
#print axioms HPTBW.Five.eqc3h3i4
#print axioms HPTBW.Five.eqc3r3i4
#print axioms HPTBW.Five.eqc3L4i3
#print axioms HPTBW.Five.eqc3L5i3
#print axioms HPTBW.Five.kp_deriv
#print axioms HPTBW.Five.match_remainder
#print axioms HPTBW.Five.match_bound
#print axioms HPTBW.Five.detuned
#print axioms HPTBW.Five.Detuned.diagonal
#print axioms HPTBW.Five.cvetaC0
#print axioms HPTBW.Five.cvvelC0
#print axioms HPTBW.Five.dlU0
#print axioms HPTBW.Five.dlM0
#print axioms HPTBW.Five.cvetaC1
#print axioms HPTBW.Five.cvvelC1
#print axioms HPTBW.Five.dlU1
#print axioms HPTBW.Five.dlM1
#print axioms HPTBW.Five.cvetaC2
#print axioms HPTBW.Five.cvvelC2
#print axioms HPTBW.Five.dlU2
#print axioms HPTBW.Five.dlM2
#print axioms HPTBW.Five.cvetaC3
#print axioms HPTBW.Five.cvvelC3
#print axioms HPTBW.Five.dlU3
#print axioms HPTBW.Five.dlM3
#print axioms HPTBW.Five.cvetaC4
#print axioms HPTBW.Five.cvvelC4
#print axioms HPTBW.Five.dlU4
#print axioms HPTBW.Five.dlM4
#print axioms HPTBW.Five.cvetaC5
#print axioms HPTBW.Five.cvvelC5
#print axioms HPTBW.Five.dlU5
#print axioms HPTBW.Five.dlM5
#print axioms HPTBW.Five.m2
#print axioms HPTBW.Five.m4
#print axioms HPTBW.Five.rows_of
#print axioms HPTBW.Five.finish
#print axioms HPTBW.Five.remainder
#print axioms HPTBW.Five.fixed_depth
#print axioms HPTBW.Five.star_pos
#print axioms HPTBW.Five.star_half
#print axioms HPTBW.Five.star_zero
#print axioms HPTBW.Five.star_fifth
#print axioms HPTBW.Five.rate_pos
#print axioms HPTBW.Five.zone
#print axioms HPTBW.Five.solve
#print axioms HPTBW.Five.qL
#print axioms HPTBW.Five.qR
#print axioms HPTBW.Five.slopes
#print axioms HPTBW.Five.jac_ne
#print axioms HPTBW.Five.res_gap
#print axioms HPTBW.Five.jet_zero
#print axioms HPTBW.Five.tail_zero
#print axioms HPTBW.Five.jet_factor
#print axioms HPTBW.Five.jet_const
#print axioms HPTBW.Five.jet_snd
#print axioms HPTBW.Five.jet_fst
#print axioms HPTBW.Five.jet_add
#print axioms HPTBW.Five.jet_clm
#print axioms HPTBW.Five.jet_neg
#print axioms HPTBW.Five.jet_sub
#print axioms HPTBW.Five.jet_bilin
#print axioms HPTBW.Five.jet_smul
#print axioms HPTBW.Five.jet_mul
#print axioms HPTBW.Five.jet_congr_real
#print axioms HPTBW.Five.tail_analytic
#print axioms HPTBW.Five.uSym_real
#print axioms HPTBW.Five.shiftedK_real
#print axioms HPTBW.Five.kSym_real
#print axioms HPTBW.Five.deltaC_an
#print axioms HPTBW.Five.freqN_an
#print axioms HPTBW.Five.uSym_an
#print axioms HPTBW.Five.shiftedK_an
#print axioms HPTBW.Five.kSym_an
#print axioms HPTBW.Five.jet_fst_pow
#print axioms HPTBW.Five.jet_deltaC
#print axioms HPTBW.Five.jet_freqN
#print axioms HPTBW.Five.jet_kSym
#print axioms HPTBW.Five.jet_uSym
#print axioms HPTBW.Five.reduction
#print axioms HPTBW.Five.critical_instability
#print axioms HPTBW.Five.second
#print axioms HPTBW.Five.fourth
#print axioms HPTBW.Five.offdiag
#print axioms HPTBW.Five.matched
#print axioms HPTBW.Five.centered
#print axioms HPTBW.Five.realize
#print axioms HPTBW.Five.columns
#print axioms HPTBW.Five.gapZero3
#print axioms HPTBW.Five.qNonzero
#print axioms HPTBW.Five.off_gap
#print axioms HPTBW.Five.off_ne
#print axioms HPTBW.Five.q_ne
#print axioms HPTBW.Five.denom
#print axioms HPTBW.Five.picks_apply
#print axioms HPTBW.Five.bordered_unit
#print axioms HPTBW.Five.eigen_of_det
#print axioms HPTBW.Five.two_roots
#print axioms HPTBW.Five.transpose
#print axioms HPTBW.Five.symbols
#print axioms HPTBW.Five.idc0h3i1
#print axioms HPTBW.Five.idc0h4i2
#print axioms HPTBW.Five.idc0h4i4
#print axioms HPTBW.Five.idc0L5i3
#print axioms HPTBW.Five.Raw.cubic
#print axioms HPTBW.Five.Raw.quintic
#print axioms HPTBW.Five.tanhPlus
#print axioms HPTBW.Five.stat0
#print axioms HPTBW.Five.stat2
#print axioms HPTBW.Five.stat3
#print axioms HPTBW.Five.stat4
#print axioms HPTBW.Five.rawQm
#print axioms HPTBW.Five.rawKm
#print axioms HPTBW.Five.rawPm
#print axioms HPTBW.Five.rawUm
#print axioms HPTBW.Five.rawGm
#print axioms HPTBW.Five.rawAm
#print axioms HPTBW.Five.rawBm
#print axioms HPTBW.Five.rawQ0
#print axioms HPTBW.Five.rawK0
#print axioms HPTBW.Five.rawP0
#print axioms HPTBW.Five.rawU0
#print axioms HPTBW.Five.rawG0
#print axioms HPTBW.Five.rawA0
#print axioms HPTBW.Five.rawB0
#print axioms HPTBW.Five.rawQ1
#print axioms HPTBW.Five.rawK1
#print axioms HPTBW.Five.rawP1
#print axioms HPTBW.Five.rawU1
#print axioms HPTBW.Five.rawG1
#print axioms HPTBW.Five.rawA1
#print axioms HPTBW.Five.rawB1
#print axioms HPTBW.Five.rawQ2
#print axioms HPTBW.Five.rawK2
#print axioms HPTBW.Five.rawP2
#print axioms HPTBW.Five.rawU2
#print axioms HPTBW.Five.rawG2
#print axioms HPTBW.Five.rawA2
#print axioms HPTBW.Five.rawB2
#print axioms HPTBW.Five.rawQ3
#print axioms HPTBW.Five.rawK3
#print axioms HPTBW.Five.rawP3
#print axioms HPTBW.Five.rawU3
#print axioms HPTBW.Five.rawG3
#print axioms HPTBW.Five.rawA3
#print axioms HPTBW.Five.rawB3
#print axioms HPTBW.Five.rawQ4
#print axioms HPTBW.Five.rawK4
#print axioms HPTBW.Five.rawP4
#print axioms HPTBW.Five.rawU4
#print axioms HPTBW.Five.rawG4
#print axioms HPTBW.Five.rawA4
#print axioms HPTBW.Five.rawB4
#print axioms HPTBW.Five.rawJac
#print axioms HPTBW.Five.rawX
#print axioms HPTBW.Five.rawW
#print axioms HPTBW.Five.Rows.row
#print axioms HPTBW.Five.Rows.at_res
#print axioms HPTBW.Five.Rows.off
#print axioms HPTBW.Five.Rows.vanish
#print axioms HPTBW.Five.stat_one
#print axioms HPTBW.Five.stat_ne
#print axioms HPTBW.Five.jet_eta
#print axioms HPTBW.Five.jet_vel
#print axioms HPTBW.Five.jet_tau
#print axioms HPTBW.Five.eta_an
#print axioms HPTBW.Five.vel_an
#print axioms HPTBW.Five.tau_an
#print axioms HPTBW.Five.eta_base
#print axioms HPTBW.Five.vel_base
#print axioms HPTBW.Five.tau_base
#print axioms HPTBW.Five.wave_carrier
#print axioms HPTBW.Five.wave_system
#print axioms HPTBW.Five.profile20
#print axioms HPTBW.Five.profile22
#print axioms HPTBW.Five.profileT
#print axioms HPTBW.Five.profile33
#print axioms HPTBW.Five.profile42
#print axioms HPTBW.Five.profile44
#print axioms HPTBW.Five.profile53
#print axioms HPTBW.Five.unpack_an
#print axioms HPTBW.Five.jet_unpack
#print axioms HPTBW.Five.unpack_sum_wave
#print axioms HPTBW.Five.unpack_range_wc
#print axioms HPTBW.Five.unpack_jet_wc
#print axioms HPTBW.Five.wave_wc_an
#print axioms HPTBW.Five.jet_scale
#print axioms HPTBW.Five.jet_scale'
#print axioms HPTBW.Five.jet_wave_carrier
#print axioms HPTBW.Five.jet_wave_system
#print axioms HPTBW.Five.wave_product
#print axioms HPTBW.Five.wave_scalar
#print axioms HPTBW.Five.etaC_carrier
#print axioms HPTBW.Five.etaC_off
#print axioms HPTBW.Five.velC_eq
#print axioms HPTBW.Five.tauC_succ
#print axioms HPTBW.Five.tauC_zero
#print axioms HPTBW.Five.etaC_zero
#print axioms HPTBW.Five.velC_zero
#print axioms HPTBW.Five.etaC_one
#print axioms HPTBW.Five.velC_one
#print axioms HPTBW.Five.etaC_neg
#print axioms HPTBW.Five.velC_neg
#print axioms HPTBW.Five.etaC_out
#print axioms HPTBW.Five.velC_out
#print axioms HPTBW.Five.etaC_parity
#print axioms HPTBW.Five.velC_parity
#print axioms HPTBW.Five.tauC_odd
#print axioms HPTBW.Five.vel20
#print axioms HPTBW.Five.source20
#print axioms HPTBW.Five.vel22
#print axioms HPTBW.Five.source22
#print axioms HPTBW.Five.vel31
#print axioms HPTBW.Five.source31
#print axioms HPTBW.Five.vel33
#print axioms HPTBW.Five.source33
#print axioms HPTBW.Five.vel42
#print axioms HPTBW.Five.source42
#print axioms HPTBW.Five.vel44
#print axioms HPTBW.Five.source44
#print axioms HPTBW.Five.vel53
#print axioms HPTBW.Five.source53
