# 从主声明可达的项目依赖

每个文件名指向冻结源码。数字为到主声明的最短边数。表内包括 elaborator 生成的辅助常量。完整直接边见 [TSV](dependencies.tsv)，项目中的全部声明索引见 [coverage.json](coverage.json)。外部库在此处作为信任边界。

## [Physical](../../../../HPTBW/Physical.lean)

- 0 `HPTBW.Physical.any_wavenumber`
- 1 `HPTBW.Physical.branch_equivalence`

## [Conjecture](../../../../HPTBW/Instability/Quadratic/Conjecture.lean)

- 1 `HPTBW.Paper.any_wavenumber`

## [HPTBW.BranchEquiv](../../../../HPTBW/PhysicalSpace/BranchEquiv.lean)

- 1 `HPTBW.Physical.from_fourier`
- 2 `HPTBW.Physical.to_fourier`
- 2 `_private.HPTBW.BranchEquiv.0.HPTBW.Physical.decode_small`
- 3 `_private.HPTBW.BranchEquiv.0.HPTBW.Physical.encode_small`

## [HPTBW.CircleBase](../../../../HPTBW/Fourier/CircleBase.lean)

- 1 `HPTBW.Physical.Circle`
- 1 `HPTBW.Physical.Fn`
- 1 `HPTBW.Physical.Smooth`
- 1 `HPTBW.Physical.T`
- 1 `HPTBW.Physical.cf`
- 2 `HPTBW.Physical.D`
- 2 `HPTBW.Physical.L`
- 2 `HPTBW.Physical.T._proof_1`
- 2 `HPTBW.Physical.cf_emb`
- 2 `HPTBW.Physical.cf_inj`
- 2 `HPTBW.Physical.emb`
- 2 `HPTBW.Physical.periodPos`
- 2 `HPTBW.Physical.syn`
- 3 `HPTBW.Physical.D._proof_1`
- 3 `HPTBW.Physical.Rapid`
- 3 `HPTBW.Physical.Sob`
- 3 `HPTBW.Physical.cf_syn`
- 3 `HPTBW.Physical.emb._proof_1`
- 3 `HPTBW.Physical.emb._proof_2`
- 3 `HPTBW.Physical.emb._proof_3`
- 3 `HPTBW.Physical.emb._proof_4`
- 3 `HPTBW.Physical.syn._proof_1`
- 3 `HPTBW.Physical.syn._proof_2`
- 4 `HPTBW.Physical.syn_sum`

## [HPTBW.CircleProduct](../../../../HPTBW/Fourier/CircleProduct.lean)

- 1 `HPTBW.Physical.RealEven`
- 2 `HPTBW.Physical.cf_eq`
- 2 `HPTBW.Physical.cf_smul`
- 2 `HPTBW.Physical.cf_sub`
- 2 `HPTBW.Physical.coeffL`
- 2 `HPTBW.Physical.coeffL_eq`
- 3 `HPTBW.Physical.coeffL._proof_1`
- 3 `HPTBW.Physical.coeffL._proof_10`
- 3 `HPTBW.Physical.coeffL._proof_11`
- 3 `HPTBW.Physical.coeffL._proof_2`
- 3 `HPTBW.Physical.coeffL._proof_3`
- 3 `HPTBW.Physical.coeffL._proof_4`
- 3 `HPTBW.Physical.coeffL._proof_5`
- 3 `HPTBW.Physical.coeffL._proof_6`
- 3 `HPTBW.Physical.coeffL._proof_7`
- 3 `HPTBW.Physical.coeffL._proof_9`
- 3 `HPTBW.Physical.product_sum`
- 3 `HPTBW.Physical.realEven_iff`
- 4 `HPTBW.Physical.bar`
- 4 `HPTBW.Physical.cf_bar`
- 4 `HPTBW.Physical.cf_flip`
- 4 `HPTBW.Physical.cf_mode`
- 4 `HPTBW.Physical.coeffL._proof_8`
- 4 `HPTBW.Physical.extL`
- 4 `HPTBW.Physical.flip`
- 5 `HPTBW.Physical.bar._proof_1`
- 5 `HPTBW.Physical.flip._proof_1`

## [HPTBW.EquationEight](../../../../HPTBW/PhysicalSpace/EquationEight.lean)

- 1 `HPTBW.Physical.Stokes`
- 1 `HPTBW.Physical.stokes_iff`
- 2 `HPTBW.Physical.Equation8`
- 2 `HPTBW.Physical.Smooth.derivative`
- 2 `HPTBW.Physical.Stokes._proof_1`
- 2 `HPTBW.Physical.equation8_iff`
- 3 `HPTBW.Physical.Equation8._proof_1`
- 3 `HPTBW.Physical.K_deriv`
- 3 `_private.HPTBW.EquationEight.0.HPTBW.Physical.physical_diff`
- 3 `_private.HPTBW.EquationEight.0.HPTBW.Physical.zero_deriv_iff`
- 4 `HPTBW.Physical.Smooth.domain`

## [HPTBW.Evolution](../../../../HPTBW/PhysicalSpace/Evolution.lean)

- 1 `HPTBW.Physical.Eigen.evolves`
- 1 `HPTBW.Physical.Growing`
- 2 `HPTBW.Physical.Bloch.scale`
- 2 `HPTBW.Physical.Domain.scale`
- 2 `HPTBW.Physical.Evolves`
- 2 `HPTBW.Physical.Evolves._proof_1`
- 2 `HPTBW.Physical.Evolves._proof_10`
- 2 `HPTBW.Physical.Evolves._proof_2`
- 2 `HPTBW.Physical.Evolves._proof_4`
- 2 `HPTBW.Physical.Evolves._proof_5`
- 2 `HPTBW.Physical.Evolves._proof_6`
- 2 `HPTBW.Physical.Evolves._proof_8`
- 2 `HPTBW.Physical.Evolves._proof_9`
- 2 `HPTBW.Physical.amp`
- 2 `HPTBW.Physical.amp_deriv`
- 2 `HPTBW.Physical.amp_norm`
- 2 `HPTBW.Physical.scaled_flux`
- 3 `HPTBW.Physical.Evolves._proof_3`
- 3 `HPTBW.Physical.Evolves._proof_7`

## [HPTBW.Model](../../../../HPTBW/Foundations/Model.lean)

- 1 `HPTBW.Paper.Branch`
- 1 `HPTBW.Paper.Collision`
- 1 `HPTBW.Paper.Eigen`
- 1 `HPTBW.Paper.H1`
- 1 `HPTBW.Paper.Steady`
- 1 `HPTBW.Paper.Stokes`
- 1 `HPTBW.Paper.Stokes.c`
- 1 `HPTBW.Paper.Stokes.u`
- 1 `HPTBW.Paper.Stokes.η`
- 1 `HPTBW.Paper.Vector`
- 1 `HPTBW.Paper.Zone`
- 1 `HPTBW.Paper.c₀`
- 1 `HPTBW.Paper.linearized`
- 1 `HPTBW.Paper.small`
- 1 `HPTBW.Paper.Ω`
- 2 `HPTBW.Paper.Instability`
- 2 `HPTBW.Paper.Profile`
- 2 `HPTBW.Paper.SmoothEven`
- 2 `HPTBW.Paper.Steady._proof_1`
- 2 `HPTBW.Paper.Stokes.mk`
- 2 `HPTBW.Paper.conv`
- 2 `HPTBW.Paper.cross`
- 2 `HPTBW.Paper.symbol`
- 2 `HPTBW.Paper.ω`
- 3 `HPTBW.Paper.P1`

## [HPTBW.Multiplier](../../../../HPTBW/PhysicalSpace/Multiplier.lean)

- 1 `HPTBW.Physical.K`
- 2 `HPTBW.Physical.K_cf`
- 3 `HPTBW.Physical.disp`
- 3 `HPTBW.Physical.disp_cf`
- 4 `HPTBW.Physical.disp._proof_1`
- 4 `HPTBW.Physical.disp_exists`

## [HPTBW.Operator](../../../../HPTBW/PhysicalSpace/Operator.lean)

- 1 `HPTBW.Physical.MatrixEigen`
- 1 `HPTBW.Physical.matrix_iff`
- 2 `HPTBW.Physical.action`
- 2 `HPTBW.Physical.action._proof_1`
- 2 `HPTBW.Physical.action._proof_2`
- 2 `HPTBW.Physical.action._proof_3`
- 2 `HPTBW.Physical.action._proof_4`
- 2 `HPTBW.Physical.action._proof_5`
- 2 `HPTBW.Physical.action._proof_7`
- 2 `HPTBW.Physical.action._proof_8`
- 2 `HPTBW.Physical.action_iff`
- 2 `HPTBW.Physical.output`
- 3 `HPTBW.Physical.action._proof_6`
- 3 `HPTBW.Physical.action._proof_9`
- 3 `HPTBW.Physical.action_fourier`
- 3 `HPTBW.Physical.output_injective`
- 4 `HPTBW.Physical.action.eq_1`

## [HPTBW.PhysicalCollision](../../../../HPTBW/PhysicalSpace/PhysicalCollision.lean)

- 1 `HPTBW.Physical.Mode`
- 1 `HPTBW.Physical.collision_modes`
- 1 `HPTBW.Physical.flat`
- 2 `HPTBW.Physical.Mode._proof_1`
- 2 `HPTBW.Physical.Mode._proof_2`
- 2 `HPTBW.Physical.Mode._proof_3`
- 2 `HPTBW.Physical.Mode._proof_4`
- 2 `HPTBW.Physical.Mode._proof_5`
- 2 `HPTBW.Physical.Mode._proof_6`
- 2 `HPTBW.Physical.Mode._proof_8`
- 2 `HPTBW.Physical.Mode._proof_9`
- 2 `HPTBW.Physical.mode_exists`
- 3 `HPTBW.Physical.Mode._proof_7`
- 3 `_private.HPTBW.PhysicalCollision.0.HPTBW.Physical.sq_omega`

## [HPTBW.PhysicalPDE](../../../../HPTBW/PhysicalSpace/PhysicalPDE.lean)

- 1 `HPTBW.Physical.Eigen`
- 1 `HPTBW.Physical.spectrum_iff`
- 2 `HPTBW.Physical.Eigen._proof_1`
- 2 `HPTBW.Physical.Eigen._proof_2`
- 2 `HPTBW.Physical.Eigen._proof_3`
- 2 `HPTBW.Physical.Eigen._proof_4`
- 2 `HPTBW.Physical.Eigen._proof_6`
- 2 `HPTBW.Physical.Eigen._proof_7`
- 2 `HPTBW.Physical.Rest._proof_1`
- 2 `HPTBW.Physical.Tangent`
- 2 `HPTBW.Physical.tangent_eigen_iff`
- 3 `HPTBW.Physical.Eigen._proof_5`
- 3 `HPTBW.Physical.Stationary._proof_1`
- 3 `HPTBW.Physical.Tangent._proof_1`
- 3 `HPTBW.Physical.bloch_sub_iff`
- 3 `HPTBW.Physical.tangent_flux`
- 3 `HPTBW.Physical.tangent_iff`
- 4 `HPTBW.Physical.Rest`
- 4 `HPTBW.Physical.rest_iff`
- 5 `HPTBW.Physical.Rest.eq_1`

## [HPTBW.PhysicalSteady](../../../../HPTBW/PhysicalSpace/PhysicalSteady.lean)

- 1 `HPTBW.Physical.Branch`
- 1 `HPTBW.Physical.Family`
- 1 `HPTBW.Physical.Family.c`
- 1 `HPTBW.Physical.Family.u`
- 1 `HPTBW.Physical.Family.η`
- 1 `HPTBW.Physical.Match`
- 1 `HPTBW.Physical.Steady`
- 1 `HPTBW.Physical.Steady._proof_1`
- 1 `HPTBW.Physical.decode`
- 1 `HPTBW.Physical.steady_iff`
- 2 `HPTBW.Physical.Family.mk`
- 2 `HPTBW.Physical.Steady.matches`
- 2 `HPTBW.Physical.cf_conv`
- 2 `HPTBW.Physical.encode`
- 2 `HPTBW.Physical.matches_decode`
- 2 `HPTBW.Physical.series`
- 2 `HPTBW.Physical.smooth_match`
- 2 `HPTBW.Physical.steady_iff._simp_1_3`
- 3 `HPTBW.Physical.coeff`
- 3 `HPTBW.Physical.coeff_eq`
- 3 `HPTBW.Physical.series_eq`
- 3 `HPTBW.Physical.smooth_match._simp_1_3`
- 3 `HPTBW.Physical.smooth_match._simp_1_4`

## [HPTBW.Variation](../../../../HPTBW/PhysicalSpace/Variation.lean)

- 1 `HPTBW.Physical.flux₁`
- 1 `HPTBW.Physical.flux₂`
- 2 `HPTBW.Physical.flux₁._proof_1`
- 2 `HPTBW.Physical.flux₁._proof_2`
- 2 `HPTBW.Physical.flux₁._proof_3`
- 2 `HPTBW.Physical.flux₂._proof_1`
- 3 `HPTBW.Physical.var₁`
- 3 `HPTBW.Physical.var₂`

## [HPTBW.Collision](../../../../HPTBW/Foundations/Collision.lean)

- 2 `HPTBW.Paper.freq`
- 3 `HPTBW.Paper.collision`
- 3 `HPTBW.Paper.scale`
- 4 `HPTBW.Paper.freq_ne`
- 4 `HPTBW.Paper.omega_neg`
- 4 `HPTBW.Paper.scale_pos`
- 5 `HPTBW.Paper.scale_sq`

## [HPTBW.Growth](../../../../HPTBW/Instability/Quadratic/Growth.lean)

- 2 `HPTBW.Paper.explicit_growth`
- 2 `HPTBW.Paper.growth`
- 3 `HPTBW.Paper.growth._proof_1`
- 3 `HPTBW.Paper.growth_eq`

## [HPTBW.Main](../../../../HPTBW/Instability/Quadratic/Main.lean)

- 2 `HPTBW.Paper.p1`
- 3 `HPTBW.Paper.germ_blocks`
- 4 `HPTBW.Paper.realized_columns`
- 5 `_private.HPTBW.Main.0.HPTBW.Paper.coupling_sum`

## [HPTBW.PhysicalEigen](../../../../HPTBW/PhysicalSpace/PhysicalEigen.lean)

- 2 `HPTBW.Physical.Bloch`
- 2 `HPTBW.Physical.Bloch._proof_1`
- 2 `HPTBW.Physical.Bloch._proof_2`
- 2 `HPTBW.Physical.Bloch._proof_3`
- 2 `HPTBW.Physical.Bloch._proof_5`
- 2 `HPTBW.Physical.Bloch._proof_6`
- 2 `HPTBW.Physical.Bloch._proof_7`
- 2 `HPTBW.Physical.Domain`
- 2 `HPTBW.Physical.PhysEigen`
- 2 `HPTBW.Physical.eigen_iff`
- 2 `HPTBW.Physical.pair`
- 2 `HPTBW.Physical.pair_H1`
- 2 `HPTBW.Physical.pair_ne`
- 2 `HPTBW.Physical.pair_surj`
- 3 `HPTBW.Physical.Bloch._proof_4`
- 3 `HPTBW.Physical.Bloch._proof_8`
- 3 `HPTBW.Physical.bloch_iff`
- 3 `HPTBW.Physical.pair_H1._simp_1_2`
- 3 `HPTBW.Physical.pair_iff`
- 4 `_private.HPTBW.PhysicalEigen.0.HPTBW.Physical.cross_eq`

## [HPTBW.Resonance](../../../../HPTBW/Foundations/Resonance.lean)

- 2 `HPTBW.wave`
- 3 `HPTBW.resonance`
- 3 `HPTBW.resonance_unique`
- 4 `HPTBW.detuning_pos`
- 4 `HPTBW.self_lt_wave`
- 4 `HPTBW.tanh_pos`
- 4 `HPTBW.tanh_strictMono`
- 4 `HPTBW.wave_continuous`
- 4 `HPTBW.wave_lt_self`
- 4 `HPTBW.wave_mono`
- 4 `HPTBW.wave_one`
- 4 `HPTBW.wave_pos`
- 4 `HPTBW.wave_sq`
- 4 `HPTBW.wave_zero`
- 5 `HPTBW.continuous_tanh`
- 5 `HPTBW.hasDerivAt_tanh`
- 5 `HPTBW.wave_deriv_pos`
- 5 `HPTBW.wave_ratio`
- 6 `HPTBW.tanh_ratio`
- 10 `HPTBW.modes`
- 11 `HPTBW.minus_strictMono`
- 11 `HPTBW.modes._proof_1_1`
- 11 `HPTBW.modes._proof_1_2`
- 11 `HPTBW.wave_neg`

## [HPTBW.Weak](../../../../HPTBW/Fourier/Weak.lean)

- 2 `HPTBW.Physical.WeakD`
- 3 `HPTBW.Physical.D.toWeak`
- 3 `HPTBW.Physical.WeakD._proof_1`
- 3 `HPTBW.Physical.WeakD._proof_2`
- 3 `HPTBW.Physical.WeakD._proof_3`
- 3 `HPTBW.Physical.WeakD._proof_5`
- 3 `HPTBW.Physical.WeakD._proof_6`
- 3 `HPTBW.Physical.WeakD._proof_7`
- 4 `HPTBW.Physical.WeakD._proof_4`
- 4 `HPTBW.Physical.sobolev_iff`
- 4 `HPTBW.Physical.weak_iff`
- 5 `HPTBW.Physical.realize_L`
- 5 `HPTBW.Physical.sobolev_L_iff`
- 5 `_private.HPTBW.Weak.0.HPTBW.Physical.inner_mode`
- 5 `_private.HPTBW.Weak.0.HPTBW.Physical.inner_series`
- 6 `HPTBW.Physical.weak_parseval`
- 6 `_private.HPTBW.Weak.0.HPTBW.Physical.norm_mode_sq`
- 7 `_private.HPTBW.Weak.0.HPTBW.Physical.mode_parseval`
- 8 `_private.HPTBW.Weak.0.HPTBW.Physical.mode_parseval._simp_1_1`

## [HPTBW.Assembly](../../../../HPTBW/Instability/Quadratic/Assembly.lean)

- 3 `HPTBW.Paper.HasBlocks`
- 3 `HPTBW.Paper.HasBlocks._proof_1`
- 4 `HPTBW.Paper.instability_of_blocks`

## [HPTBW.Carrier](../../../../HPTBW/Stokes/Carrier.lean)

- 3 `HPTBW.Paper.symbol.eq_1`
- 4 `HPTBW.Rop`
- 4 `HPTBW.carrier_c₀_pos`
- 4 `HPTBW.phi`
- 5 `HPTBW.Rop._proof_1`
- 5 `HPTBW.Rop._proof_2`
- 5 `HPTBW.Rop_apply`
- 5 `HPTBW.carrier_c₀_sq`
- 5 `HPTBW.carrier_ne`
- 5 `HPTBW.mean1`
- 5 `HPTBW.mean1._proof_2`
- 5 `HPTBW.phi_apply`
- 5 `_private.HPTBW.Carrier.0.HPTBW.rinv`
- 5 `_private.HPTBW.Carrier.0.HPTBW.rinv_bound`
- 6 `HPTBW.Rop.eq_1`
- 6 `HPTBW.carrier_gap`
- 6 `HPTBW.mean1._proof_1`
- 6 `HPTBW.mean1._proof_3`
- 6 `HPTBW.mean1._proof_4`
- 6 `HPTBW.symbol_neg`
- 6 `HPTBW.unpack_Rop`
- 6 `HPTBW.unpack_phi`
- 6 `_private.HPTBW.Carrier.0.HPTBW.rinv.eq_1`
- 7 `HPTBW.carrier_K0_gt_one`
- 7 `HPTBW.carrier_gap._proof_1_1`
- 7 `HPTBW.carrier_gap._proof_1_2`
- 7 `HPTBW.mean1_apply`
- 7 `_private.HPTBW.Carrier.0.HPTBW.symbol_le_two_pos`
- 7 `_private.HPTBW.Carrier.0.HPTBW.symbol_two_lt`
- 8 `HPTBW.carrier_c₀_lt`
- 8 `_private.HPTBW.Carrier.0.HPTBW.ratio_decreasing`
- 8 `_private.HPTBW.Carrier.0.HPTBW.symbol_le_two_pos._proof_1_1`

## [HPTBW.CarrierSymm](../../../../HPTBW/Stokes/CarrierSymm.lean)

- 3 `HPTBW.SymJet`
- 3 `HPTBW.profileData`
- 4 `HPTBW.SymJet._proof_1`
- 4 `HPTBW.avg1`
- 4 `HPTBW.avg1._proof_1`
- 4 `HPTBW.avg1._proof_2`
- 5 `HPTBW.avg1._proof_3`
- 5 `HPTBW.avg1._proof_4`
- 5 `HPTBW.avg1._proof_5`
- 5 `HPTBW.avg1._proof_6`
- 5 `HPTBW.avg1._proof_7`
- 5 `HPTBW.avg1_conjW`
- 5 `HPTBW.avg1_reflectW`
- 5 `HPTBW.conjW_Rop`
- 5 `HPTBW.conjW_phi`
- 5 `HPTBW.reflectW_Rop`
- 5 `HPTBW.reflectW_phi`
- 6 `HPTBW.avg1_apply`
- 6 `HPTBW.reflectW_Rop._simp_1_1`
- 6 `HPTBW.reflectW_phi._simp_1_1`
- 7 `_private.HPTBW.CarrierSymm.0.HPTBW.neg_carrier`
- 8 `HPTBW.avg1_even`
- 8 `_private.HPTBW.CarrierSymm.0.HPTBW.neg_carrier._proof_1_1`

## [HPTBW.CircleDeriv](../../../../HPTBW/Fourier/CircleDeriv.lean)

- 3 `HPTBW.Physical.D.cf_eq`
- 3 `HPTBW.Physical.D_mode`

## [HPTBW.Existence](../../../../HPTBW/Stokes/Existence.lean)

- 3 `HPTBW.Paper.Germ.branch`
- 4 `HPTBW.Paper.Germ`
- 4 `HPTBW.Paper.Germ._proof_1`
- 4 `HPTBW.Paper.Germ._proof_2`

## [HPTBW.Extend](../../../../HPTBW/Instability/Quadratic/Extend.lean)

- 3 `HPTBW.Paper.of_germ_blocks`
- 4 `HPTBW.Paper.GermBlocks`
- 4 `HPTBW.Paper.GermBlocks._proof_1`
- 4 `HPTBW.Paper.extend`

## [HPTBW.Harmonic](../../../../HPTBW/Stokes/Harmonic.lean)

- 3 `HPTBW.harmonicE`
- 3 `HPTBW.middleGreen`
- 3 `HPTBW.middleOperator`
- 3 `HPTBW.physicalM`
- 3 `HPTBW.physicalN`
- 3 `HPTBW.physical_signs`
- 3 `HPTBW.scaledK`
- 4 `HPTBW.eliminate_at_collision`
- 4 `HPTBW.firstMode._proof_1`
- 4 `HPTBW.harmonicE._proof_1`
- 4 `HPTBW.harmonicE._proof_2`
- 4 `HPTBW.harmonic_iff`
- 4 `HPTBW.middle_inverse`
- 4 `HPTBW.modeCoupling`
- 4 `HPTBW.physicalN._proof_1`
- 4 `HPTBW.physical_projections`
- 5 `HPTBW.firstMode`
- 5 `HPTBW.modeCoupling_eq`
- 5 `HPTBW.scaledK_two`
- 5 `HPTBW.secondMode`
- 5 `_private.HPTBW.Harmonic.0.HPTBW.tanh_step`
- 6 `_private.HPTBW.Harmonic.0.HPTBW.tanh_add_pos`

## [HPTBW.ProductRule](../../../../HPTBW/Fourier/ProductRule.lean)

- 3 `HPTBW.Physical.timesL`
- 4 `HPTBW.Physical.WeakD.const_mul`
- 4 `HPTBW.Physical.WeakD.sub`
- 4 `HPTBW.Physical.product_rule`
- 4 `HPTBW.Physical.timesL._proof_1`
- 4 `HPTBW.Physical.timesL._proof_2`
- 4 `_private.HPTBW.ProductRule.0.HPTBW.Physical.mul_mem`
- 5 `HPTBW.Physical.D.bar_deriv`
- 5 `HPTBW.Physical.timesL_emb`
- 5 `HPTBW.Physical.timesL_inner`

## [HPTBW.RealGerm](../../../../HPTBW/Stokes/RealGerm.lean)

- 3 `HPTBW.symmetric_germ`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.conjJet`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.conjJet._proof_1`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.conj_G`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.fixed_symmetry`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.flipJet`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.flipJet._proof_1`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.flipJet._proof_2`
- 4 `_private.HPTBW.RealGerm.0.HPTBW.flip_G`

## [HPTBW.Schur](../../../../HPTBW/Reduction/Schur.lean)

- 3 `HPTBW.Blocks`
- 3 `HPTBW.Blocks.Regular`
- 3 `HPTBW.Blocks.e₁`
- 3 `HPTBW.Blocks.e₂`
- 3 `HPTBW.Blocks.reduced`
- 3 `HPTBW.Blocks.row`
- 3 `HPTBW.Two`
- 4 `HPTBW.Blocks.A`
- 4 `HPTBW.Blocks.B`
- 4 `HPTBW.Blocks.C`
- 4 `HPTBW.Blocks.D`
- 4 `HPTBW.Blocks.Regular._proof_1`
- 4 `HPTBW.Blocks.Regular._proof_2`
- 4 `HPTBW.Blocks.Regular._proof_3`
- 4 `HPTBW.Blocks.Regular._proof_4`
- 4 `HPTBW.Blocks.det`
- 4 `HPTBW.Blocks.local_lift`
- 4 `HPTBW.Blocks.mk`
- 4 `HPTBW.Blocks.reduced._proof_1`
- 4 `HPTBW.Blocks.reduced._proof_2`
- 4 `HPTBW.Blocks.regular_det`
- 4 `HPTBW.StrictAt`
- 5 `HPTBW.Blocks.lift_det_zero`
- 5 `HPTBW.Blocks.regular_eval`
- 6 `HPTBW.Blocks.liftQ`
- 6 `HPTBW.Blocks.regular_reduced`
- 6 `HPTBW.Blocks.row_lift`

## [HPTBW.Shifted](../../../../HPTBW/PhysicalSpace/Shifted.lean)

- 3 `HPTBW.Physical.ksym`
- 3 `HPTBW.Physical.liftWave`
- 3 `HPTBW.Physical.shiftedK`
- 3 `HPTBW.Physical.shifted_cf`
- 3 `HPTBW.Physical.shifted_deriv`
- 4 `HPTBW.Physical.ksym_cancel`
- 4 `HPTBW.Physical.phase`
- 4 `HPTBW.Physical.shifted_abs`
- 4 `HPTBW.Physical.shifted_zero`
- 5 `HPTBW.Physical.ksym_bound`
- 5 `HPTBW.Physical.shifted_zero._simp_1_4`
- 5 `HPTBW.Physical.shifted_zero._simp_1_5`

## [HPTBW.Sign](../../../../HPTBW/Instability/Quadratic/Sign.lean)

- 3 `HPTBW.F`
- 4 `HPTBW.N`
- 4 `HPTBW.N._proof_1`
- 4 `HPTBW.bound`
- 4 `HPTBW.bound._proof_1`
- 4 `HPTBW.numerator_pos`
- 5 `HPTBW.N._proof_2`
- 5 `HPTBW.N._proof_3`
- 5 `HPTBW.N._proof_4`
- 5 `HPTBW.N._proof_5`
- 5 `HPTBW.N._proof_6`
- 5 `HPTBW.N._proof_7`
- 5 `HPTBW.N._proof_8`
- 5 `HPTBW.Sm`
- 5 `HPTBW.Sn`
- 5 `HPTBW.b`
- 5 `HPTBW.b._proof_1`
- 5 `HPTBW.b._proof_2`
- 5 `HPTBW.b._proof_3`
- 5 `HPTBW.b._proof_4`
- 5 `HPTBW.bound._proof_2`
- 5 `HPTBW.c`
- 5 `HPTBW.identity`
- 5 `HPTBW.posPoly`
- 5 `HPTBW.posPoly._proof_1`
- 5 `HPTBW.posPoly._proof_2`
- 5 `HPTBW.posPoly._proof_3`
- 5 `HPTBW.posPoly._proof_4`
- 5 `HPTBW.posPoly._proof_5`
- 5 `HPTBW.posPoly._proof_6`
- 5 `HPTBW.posPoly._proof_7`
- 5 `HPTBW.posPoly._proof_8`
- 5 `HPTBW.posPoly._proof_9`
- 6 `HPTBW.c._proof_1`
- 6 `HPTBW.c._proof_2`

## [HPTBW.SmallCircle](../../../../HPTBW/Fourier/SmallCircle.lean)

- 3 `HPTBW.Physical.small_cf`
- 4 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.deriv_exists`
- 4 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.mass`
- 4 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.slope_estimates`
- 4 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.sum_limit`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.Dmass`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.deriv_relation`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.filtered_mass`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.flux_deriv`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.mass_le`
- 5 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.mass_mono`
- 6 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.mass_int`
- 6 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.mass_sum`
- 6 `_private.HPTBW.SmallCircle.0.HPTBW.Physical.symbol_bound`

## [HPTBW.SmoothCircle](../../../../HPTBW/Fourier/SmoothCircle.lean)

- 3 `HPTBW.Physical.smooth_iff`
- 3 `HPTBW.Physical.sob_abs`
- 4 `HPTBW.Physical.D_syn`
- 4 `_private.HPTBW.SmoothCircle.0.HPTBW.Physical.invWt`
- 4 `_private.HPTBW.SmoothCircle.0.HPTBW.Physical.rapid_of_tower`
- 4 `_private.HPTBW.SmoothCircle.0.HPTBW.Physical.sob_sum`
- 5 `HPTBW.Physical.D.sob`
- 5 `HPTBW.Physical.sob_bound`
- 5 `_private.HPTBW.SmoothCircle.0.HPTBW.Physical.invWt_sum`
- 5 `_private.HPTBW.SmoothCircle.0.HPTBW.Physical.syn_eval`

## [HPTBW.Split](../../../../HPTBW/Analysis/Split.lean)

- 3 `HPTBW.Blocks.complex_split`
- 3 `HPTBW.Blocks.root`
- 4 `HPTBW.Blocks.root.eq_1`
- 4 `HPTBW.Blocks.root_im`

## [HPTBW.Steady](../../../../HPTBW/Stokes/Steady.lean)

- 3 `HPTBW.Paper.stokes`
- 4 `HPTBW.Paper.pr`
- 4 `HPTBW.Paper.speed`
- 4 `HPTBW.Paper.steady_germ`
- 4 `HPTBW.Paper.vel`
- 4 `HPTBW.Paper.vel._proof_1`
- 4 `HPTBW.Paper.vel._proof_2`
- 5 `HPTBW.Paper.carrier_exact`
- 5 `HPTBW.Paper.fixed_profiles`
- 5 `HPTBW.Paper.profile_equations`
- 6 `HPTBW.Paper.kin`
- 6 `HPTBW.Paper.speed_eq`
- 6 `HPTBW.Paper.un_add`
- 6 `HPTBW.Paper.un_sm`
- 6 `HPTBW.Paper.un_sub`
- 7 `HPTBW.Paper.forcing`
- 7 `HPTBW.Paper.vel.eq_1`
- 8 `HPTBW.profileData.eq_1`

## [HPTBW.Transfer](../../../../HPTBW/Instability/Quadratic/Transfer.lean)

- 3 `HPTBW.Paper.Chart`
- 3 `HPTBW.Paper.Chart.domain`
- 3 `HPTBW.Paper.Chart.factor`
- 3 `HPTBW.Paper.Chart.out`
- 3 `HPTBW.Paper.Chart.out_zero`
- 3 `HPTBW.Paper.Chart.recover`
- 3 `HPTBW.Paper.Chart.synth`
- 3 `HPTBW.Paper.drift`
- 3 `HPTBW.Paper.drift_eq`
- 3 `HPTBW.Paper.shift`
- 4 `HPTBW.Paper.Chart.mk`
- 4 `HPTBW.Paper.drift._proof_1`
- 5 `HPTBW.Paper.transfer`
- 7 `HPTBW.Paper.shift.eq_1`

## [HPTBW.Uniqueness](../../../../HPTBW/Stokes/Uniqueness.lean)

- 3 `HPTBW.Paper.local_unique`
- 4 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.small_norm`
- 4 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.small_radius`
- 4 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.system_unique`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.System`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.absorb`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.bothRes`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_1`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_2`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_3`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_4`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_5`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_6`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_7`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin._proof_8`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.profile_diff`
- 5 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.speed_diff`
- 6 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.firstRes`
- 6 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.nonlin_diff`
- 6 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.profile_diff._abel_1_1`
- 6 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.residual_diff`
- 7 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.conv_diff`
- 7 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.smul_diff`
- 8 `_private.HPTBW.Uniqueness.0.HPTBW.Paper.conv_diff._abel_1_1`

## [HPTBW.Waves](../../../../HPTBW/Stokes/Waves.lean)

- 3 `HPTBW.Data.G`
- 3 `HPTBW.Data.Jet`
- 4 `HPTBW.Data`
- 4 `HPTBW.Data.f`
- 4 `HPTBW.Data.g`
- 4 `HPTBW.Data.mk`
- 4 `HPTBW.Data.solve`
- 4 `HPTBW.Data.speed`
- 4 `HPTBW.Data.φ`
- 5 `HPTBW.Data.B`
- 5 `HPTBW.Data.R`
- 5 `HPTBW.Data.analytic_G`
- 5 `HPTBW.Data.lhs`
- 5 `HPTBW.Data.lhs._proof_1`
- 5 `HPTBW.Data.lhs._proof_2`
- 5 `HPTBW.Data.lhs._proof_3`
- 5 `HPTBW.Data.lhs._proof_4`
- 5 `HPTBW.Data.rhs`
- 5 `HPTBW.Data.rhs._proof_1`
- 5 `HPTBW.Data.μ`

## [HPTBW.Weight](../../../../HPTBW/Fourier/Weight.lean)

- 3 `HPTBW.W`
- 4 `HPTBW.unpack`
- 4 `HPTBW.unpack_small`
- 5 `HPTBW.unpack_abs_re_le`
- 5 `HPTBW.wt`
- 6 `HPTBW.unpack_norm`
- 6 `HPTBW.unpack_smoothEven`
- 6 `HPTBW.wt._proof_1`
- 6 `HPTBW.wt_ge_one`
- 6 `HPTBW.wt_pos`
- 6 `HPTBW.wt_sub_mul`
- 7 `HPTBW.unpack.eq_1`
- 7 `HPTBW.unpack_H1`
- 7 `HPTBW.unpack_summable`
- 7 `HPTBW.wt_neg`
- 8 `HPTBW.polynomial_weight_bound`
- 8 `_private.HPTBW.Weight.0.HPTBW.unpack_scalar_H1`
- 9 `HPTBW.unpack_norm_le`
- 9 `HPTBW.wt.eq_1`

## [HPTBW.WeightedConv](../../../../HPTBW/Fourier/WeightedConv.lean)

- 3 `HPTBW.Paper.conv.eq_1`
- 4 `HPTBW.conjW`
- 4 `HPTBW.conjW_smul`
- 4 `HPTBW.reflectW`
- 4 `HPTBW.wc`
- 5 `HPTBW.conjW._proof_1`
- 5 `HPTBW.conjW._proof_2`
- 5 `HPTBW.conjW._proof_3`
- 5 `HPTBW.conjW._proof_5`
- 5 `HPTBW.conjW._proof_6`
- 5 `HPTBW.conjW_wc`
- 5 `HPTBW.reflectW._proof_1`
- 5 `HPTBW.reflectW._proof_2`
- 5 `HPTBW.reflectW._proof_3`
- 5 `HPTBW.reflectW._proof_5`
- 5 `HPTBW.reflectW._proof_7`
- 5 `HPTBW.reflectW._proof_8`
- 5 `HPTBW.reflectW_wc`
- 5 `HPTBW.unpack_conv`
- 5 `HPTBW.unpack_smoothEven_of_fixed`
- 5 `_private.HPTBW.WeightedConv.0.HPTBW.weightRatio`
- 5 `_private.HPTBW.WeightedConv.0.HPTBW.weightRatio_le`
- 6 `HPTBW.conjW._proof_4`
- 6 `HPTBW.conjW_apply`
- 6 `HPTBW.reflectW._proof_4`
- 6 `HPTBW.reflectW._proof_6`
- 6 `HPTBW.reflectW_apply`
- 6 `HPTBW.unpack_conjW`
- 6 `HPTBW.unpack_injective`
- 6 `HPTBW.unpack_real`
- 6 `HPTBW.unpack_reflectW`
- 6 `HPTBW.unpack_wc`
- 6 `_private.HPTBW.WeightedConv.0.HPTBW.reflected_norm_sum`
- 6 `_private.HPTBW.WeightedConv.0.HPTBW.weightRatio.eq_1`
- 7 `HPTBW.wc_comm`
- 8 `HPTBW.unpack_cross`

## [HPTBW.BaseInverse](../../../../HPTBW/Reduction/BaseInverse.lean)

- 4 `HPTBW.WOp2`
- 5 `HPTBW.WOp2._proof_1`
- 5 `HPTBW.WOp2._proof_2`
- 5 `HPTBW.pairAt`
- 6 `HPTBW.baseProj`
- 6 `HPTBW.stabil`
- 6 `HPTBW.stabil_isUnit`
- 7 `HPTBW.modeProj`
- 7 `HPTBW.modeProj._proof_1`
- 7 `HPTBW.pairAt_ext`
- 7 `HPTBW.stabil_bijective`
- 7 `_private.HPTBW.BaseInverse.0.HPTBW.stabil_summable`
- 8 `_private.HPTBW.BaseInverse.0.HPTBW.q_ne`
- 8 `_private.HPTBW.BaseInverse.0.HPTBW.stabil_end`
- 8 `_private.HPTBW.BaseInverse.0.HPTBW.stabil_off`
- 8 `_private.HPTBW.BaseInverse.0.HPTBW.stabil_summable._simp_1_2`
- 9 `HPTBW.stabil.eq_1`
- 9 `_private.HPTBW.BaseInverse.0.HPTBW.endBlock`
- 9 `_private.HPTBW.BaseInverse.0.HPTBW.endBlock.eq_1`
- 9 `_private.HPTBW.BaseInverse.0.HPTBW.endBlock_bijective`
- 10 `_private.HPTBW.BaseInverse.0.HPTBW.endInv`

## [HPTBW.Coupling](../../../../HPTBW/Instability/Quadratic/Coupling.lean)

- 4 `HPTBW.Bmn`
- 4 `HPTBW.Bnm`
- 4 `HPTBW.Dz`
- 4 `HPTBW.E2`
- 4 `HPTBW.Kz`
- 4 `HPTBW.gap_eq`
- 4 `HPTBW.gap_pos`
- 4 `HPTBW.midD`
- 4 `HPTBW.projection_product`
- 4 `HPTBW.projection_signs`
- 4 `HPTBW.scaled_projection_product`
- 4 `HPTBW.slopeA`
- 4 `HPTBW.slopeB`
- 5 `HPTBW.E2._proof_1`
- 5 `HPTBW.W11`
- 5 `HPTBW.W12`
- 5 `HPTBW.W21`
- 5 `HPTBW.auxH`
- 5 `HPTBW.auxH._proof_1`
- 5 `HPTBW.auxH._proof_2`
- 5 `HPTBW.auxJ`
- 5 `HPTBW.auxJ_pos`
- 5 `HPTBW.eliminate`
- 5 `HPTBW.projection`
- 5 `HPTBW.projection_formulas`
- 5 `HPTBW.projection_normalization`
- 6 `HPTBW.W11._proof_1`
- 6 `HPTBW.auxH_pos`
- 6 `HPTBW.commonFactor`
- 6 `HPTBW.commonFactor_eq_F`
- 6 `HPTBW.projection_eq`

## [HPTBW.Factory](../../../../HPTBW/Reduction/Factory.lean)

- 4 `HPTBW.PencilData`
- 4 `HPTBW.PencilData.blocks`
- 4 `HPTBW.PencilData.regular`
- 5 `HPTBW.PencilData.J`
- 5 `HPTBW.PencilData.M`
- 5 `HPTBW.PencilData.N`
- 5 `HPTBW.PencilData.Q`
- 5 `HPTBW.PencilData.Q._proof_2`
- 5 `HPTBW.PencilData.R`
- 5 `HPTBW.PencilData.T`
- 5 `HPTBW.PencilData.U`
- 5 `HPTBW.PencilData.U._proof_1`
- 5 `HPTBW.PencilData.U._proof_2`
- 5 `HPTBW.PencilData.U._proof_3`
- 5 `HPTBW.PencilData.V`
- 5 `HPTBW.PencilData.input`
- 5 `HPTBW.PencilData.mk`
- 5 `HPTBW.PencilData.output`
- 5 `HPTBW.PencilData.reg`
- 5 `HPTBW.PencilData.unit`
- 6 `HPTBW.PencilData.E`
- 6 `HPTBW.PencilData.Q._proof_1`
- 6 `HPTBW.PencilData.Q_apply`
- 6 `HPTBW.PencilData.S`
- 6 `HPTBW.PencilData.base_column`
- 6 `HPTBW.PencilData.factor`
- 6 `HPTBW.PencilData.jnv`
- 6 `HPTBW.PencilData.jt`
- 6 `HPTBW.PencilData.jv`
- 6 `HPTBW.PencilData.recover`
- 7 `HPTBW.PencilData.sr`
- 7 `HPTBW.PencilData.tv`

## [HPTBW.FullPencil](../../../../HPTBW/Reduction/FullPencil.lean)

- 4 `HPTBW.Paper.FullPencil`
- 4 `HPTBW.Paper.FullPencil.M`
- 5 `HPTBW.Paper.FullPencil.T`
- 5 `HPTBW.Paper.FullPencil.mk`
- 5 `HPTBW.Paper.FullPencil.reg`
- 5 `HPTBW.Paper.analytic_pencil`
- 5 `HPTBW.Paper.fullN`
- 5 `HPTBW.Paper.fullN_apply`
- 6 `HPTBW.Paper.FullPencil.base`
- 6 `HPTBW.Paper.FullPencil.factor`
- 6 `HPTBW.Paper.FullPencil.zero`
- 6 `HPTBW.Paper.fullN._proof_1`
- 6 `HPTBW.Paper.fullN._proof_2`
- 6 `HPTBW.Paper.fullN._proof_4`
- 6 `HPTBW.Paper.fullN._proof_5`
- 6 `HPTBW.Paper.fullN.eq_1`
- 6 `HPTBW.Paper.pencil_near_zero`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.base_apply`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.expanded`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second_analytic`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second_apply`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile._proof_1`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile._proof_2`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile_apply`
- 6 `_private.HPTBW.FullPencil.0.HPTBW.Paper.un_diag`
- 7 `HPTBW.Paper.analytic_comp`
- 7 `HPTBW.Paper.fullN._proof_3`
- 7 `HPTBW.Paper.pencil_near_zero._proof_1_1`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second._proof_1`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second._proof_2`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second._proof_3`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.second.eq_1`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile._proof_3`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile._proof_4`
- 7 `_private.HPTBW.FullPencil.0.HPTBW.Paper.tile._proof_5`

## [HPTBW.Implicit](../../../../HPTBW/Analysis/Implicit.lean)

- 4 `HPTBW.implicitRoot_slice`
- 5 `HPTBW.implicitRoot`

## [HPTBW.Multipliers](../../../../HPTBW/Fourier/Multipliers.lean)

- 4 `HPTBW.WSeq`
- 5 `HPTBW.multiplier`
- 6 `HPTBW.WOp`
- 6 `HPTBW.WOp._proof_1`
- 6 `HPTBW.WOp._proof_2`
- 6 `HPTBW.multiplier._proof_1`
- 6 `HPTBW.multiplier._proof_3`
- 6 `HPTBW.multiplier._proof_5`
- 6 `HPTBW.multiplier._proof_6`
- 6 `HPTBW.multiplier_apply`
- 7 `HPTBW.multiplier._proof_2`
- 7 `HPTBW.multiplier._proof_4`
- 7 `HPTBW.shift_bound`
- 7 `HPTBW.wseq_hasSum`
- 8 `HPTBW.reciprocal_family`
- 8 `HPTBW.shift_bound._proof_1_1`
- 8 `HPTBW.tanh_family`
- 9 `_private.HPTBW.Multipliers.0.HPTBW.quotient_family`
- 9 `_private.HPTBW.Multipliers.0.HPTBW.shifted_tanh`

## [HPTBW.Normal](../../../../HPTBW/Stokes/Normal.lean)

- 4 `HPTBW.Data.flow`
- 4 `HPTBW.Data.surface`
- 6 `HPTBW.Data.first`
- 6 `HPTBW.Data.second`
- 7 `HPTBW.Data.g.eq_1`
- 7 `HPTBW.Data.linear_part`
- 8 `HPTBW.Data.balance`

## [HPTBW.Raw](../../../../HPTBW/Stokes/Raw.lean)

- 4 `HPTBW.rawD`
- 4 `HPTBW.rawD_tendsto`
- 4 `HPTBW.rawU`
- 4 `HPTBW.rawU_apply`
- 4 `HPTBW.rawU_tendsto`
- 4 `HPTBW.raw_eqs`
- 4 `HPTBW.rawη`
- 4 `HPTBW.rawη_apply`
- 4 `HPTBW.rawη_tendsto`
- 5 `HPTBW.rawU._proof_1`
- 5 `HPTBW.rawU._proof_2`
- 5 `_private.HPTBW.Raw.0.HPTBW.rawOf`
- 5 `_private.HPTBW.Raw.0.HPTBW.rawOf_apply`
- 5 `_private.HPTBW.Raw.0.HPTBW.rawOf_tendsto`
- 5 `_private.HPTBW.Raw.0.HPTBW.raw_first`
- 5 `_private.HPTBW.Raw.0.HPTBW.raw_second`
- 6 `HPTBW.rawD.eq_1`
- 6 `_private.HPTBW.Raw.0.HPTBW.rawOf.eq_1`
- 6 `_private.HPTBW.Raw.0.HPTBW.raw_uu`
- 6 `_private.HPTBW.Raw.0.HPTBW.raw_ηu`

## [HPTBW.Realize](../../../../HPTBW/Reduction/Realize.lean)

- 4 `HPTBW.Paper.FullPencil.chart`
- 4 `HPTBW.Paper.FullPencil.data`
- 5 `HPTBW.Paper.FullPencil.chart._proof_1`
- 5 `HPTBW.Paper.FullPencil.chart._proof_2`
- 5 `HPTBW.Paper.FullPencil.chart._proof_3`
- 5 `HPTBW.Paper.FullPencil.chart._proof_4`
- 5 `HPTBW.Paper.FullPencil.correction`
- 5 `HPTBW.Paper.FullPencil.data._proof_3`
- 5 `HPTBW.Paper.FullPencil.data._proof_4`
- 5 `HPTBW.Paper.FullPencil.data._proof_5`
- 5 `HPTBW.Paper.FullPencil.data._proof_9`
- 5 `HPTBW.Paper.FullPencil.rows`
- 5 `HPTBW.Paper.FullPencil.rows._proof_1`
- 5 `HPTBW.Paper.FullPencil.rows._proof_2`
- 5 `HPTBW.Paper.FullPencil.rows._proof_3`
- 6 `HPTBW.Paper.FullPencil.data._proof_1`
- 6 `HPTBW.Paper.FullPencil.data._proof_2`
- 6 `HPTBW.Paper.FullPencil.data._proof_6`
- 6 `HPTBW.Paper.FullPencil.data._proof_7`
- 6 `HPTBW.Paper.FullPencil.data._proof_8`
- 6 `HPTBW.Paper.FullPencil.rows_apply`

## [HPTBW.Wiener](../../../../HPTBW/Fourier/Wiener.lean)

- 4 `HPTBW.Wiener`
- 4 `HPTBW.convL`
- 5 `HPTBW.convK`
- 5 `_private.HPTBW.Wiener.0.HPTBW.unitKernel_le`
- 6 `HPTBW.convK._proof_1`
- 6 `HPTBW.convK._proof_3`
- 6 `HPTBW.wiener_hasSum_norm`
- 6 `_private.HPTBW.Wiener.0.HPTBW.productBilin`
- 7 `HPTBW.convK._proof_2`
- 7 `HPTBW.convK_apply`
- 7 `HPTBW.convL_apply`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productBilin._proof_1`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productBilin._proof_2`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productBilin._proof_3`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productBilin._proof_4`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productBilin._proof_5`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productK`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productK._proof_1`
- 7 `_private.HPTBW.Wiener.0.HPTBW.productK_norm`
- 8 `HPTBW.norm_convL_le`
- 8 `HPTBW.summable_convK`
- 8 `_private.HPTBW.Wiener.0.HPTBW.productK_apply`
- 8 `_private.HPTBW.Wiener.0.HPTBW.terms`
- 8 `_private.HPTBW.Wiener.0.HPTBW.terms_abs`
- 8 `_private.HPTBW.Wiener.0.HPTBW.terms_bound`
- 9 `HPTBW.norm_convK_le`
- 9 `HPTBW.summable_norm_convK`
- 9 `_private.HPTBW.Wiener.0.HPTBW.shiftK`
- 9 `_private.HPTBW.Wiener.0.HPTBW.shiftK_le`
- 9 `_private.HPTBW.Wiener.0.HPTBW.terms._proof_1`
- 9 `_private.HPTBW.Wiener.0.HPTBW.terms._proof_2`
- 9 `_private.HPTBW.Wiener.0.HPTBW.terms.eq_1`
- 9 `_private.HPTBW.Wiener.0.HPTBW.terms_sum`
- 10 `_private.HPTBW.Wiener.0.HPTBW.shiftK._proof_1`
- 10 `_private.HPTBW.Wiener.0.HPTBW.shift_bound`
- 10 `_private.HPTBW.Wiener.0.HPTBW.shifted_hasSum`

## [HPTBW.Direct](../../../../HPTBW/Instability/Quadratic/Direct.lean)

- 5 `HPTBW.Paper.FullPencil.direct`
- 5 `HPTBW.Paper.FullPencil.directDiag`
- 5 `HPTBW.Paper.FullPencil.directOff`
- 6 `HPTBW.Paper.FullPencil.directDiag._proof_1`
- 6 `HPTBW.Paper.FullPencil.directOff._proof_1`
- 6 `_private.HPTBW.Direct.0.HPTBW.Paper.FullPencil.direct_row`

## [HPTBW.Endpoints](../../../../HPTBW/Instability/Quadratic/Endpoints.lean)

- 5 `HPTBW.pencil`
- 6 `HPTBW.Endpoint`
- 6 `HPTBW.endpoints`
- 7 `_private.HPTBW.Endpoints.0.HPTBW.endpoint_of_dispersion`
- 8 `_private.HPTBW.Endpoints.0.HPTBW.endpoint_of_factor`

## [HPTBW.Fixed](../../../../HPTBW/Analysis/Fixed.lean)

- 5 `HPTBW.fixed_germ`

## [HPTBW.Indirect](../../../../HPTBW/Instability/Quadratic/Indirect.lean)

- 5 `HPTBW.Paper.FullPencil.indirect`
- 5 `HPTBW.Paper.FullPencil.indirect_rows`
- 6 `HPTBW.Paper.FullPencil.indirect._proof_1`

## [HPTBW.Projections](../../../../HPTBW/Reduction/Projections.lean)

- 5 `HPTBW.J`
- 5 `HPTBW.JN1V`
- 5 `HPTBW.JV`
- 5 `HPTBW.V`
- 6 `HPTBW.JT0`
- 6 `HPTBW.J_apply`
- 6 `HPTBW.T0V`
- 6 `HPTBW.V._proof_1`
- 6 `HPTBW.V._proof_2`
- 6 `HPTBW.VJ`
- 6 `HPTBW.unpack_V`
- 6 `_private.HPTBW.Projections.0.HPTBW.insertLine`
- 6 `_private.HPTBW.Projections.0.HPTBW.insertLine._proof_2`
- 6 `_private.HPTBW.Projections.0.HPTBW.insertLine._proof_5`
- 6 `_private.HPTBW.Projections.0.HPTBW.readLine`
- 6 `_private.HPTBW.Projections.0.HPTBW.unpack_sum_pair`
- 7 `HPTBW.pairAt_V`
- 7 `_private.HPTBW.Projections.0.HPTBW.insertLine._proof_1`
- 7 `_private.HPTBW.Projections.0.HPTBW.insertLine._proof_3`
- 7 `_private.HPTBW.Projections.0.HPTBW.insertLine._proof_4`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine._proof_1`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine._proof_2`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine._proof_3`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine._proof_4`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine._proof_5`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine_apply`
- 7 `_private.HPTBW.Projections.0.HPTBW.readLine_zero`
- 8 `_private.HPTBW.Projections.0.HPTBW.insertLine_apply`

## [HPTBW.Residual](../../../../HPTBW/Reduction/Residual.lean)

- 5 `HPTBW.Paper.emit`
- 6 `HPTBW.Paper.emit_H1`
- 6 `HPTBW.Paper.emit_inj`
- 6 `HPTBW.Paper.emit_zero`
- 6 `HPTBW.Paper.residual`
- 7 `HPTBW.Paper.freq.eq_1`
- 7 `_private.HPTBW.Residual.0.HPTBW.Paper.cross_emit`
- 7 `_private.HPTBW.Residual.0.HPTBW.Paper.cross_vel`
- 7 `_private.HPTBW.Residual.0.HPTBW.Paper.scaledK_restore`

## [HPTBW.Via](../../../../HPTBW/Instability/Quadratic/Via.lean)

- 5 `HPTBW.Paper.midResponse`
- 6 `HPTBW.Paper.via_modes`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.amp`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.coeff`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.correction_at`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.inv_neg_add`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.middle_response`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.outerResponse`
- 7 `_private.HPTBW.Via.0.HPTBW.Paper.outer_response`
- 8 `HPTBW.Paper.midResponse.eq_1`

## [HPTBW.CarrierSquares](../../../../HPTBW/Stokes/CarrierSquares.lean)

- 6 `HPTBW.unpack_wc_phi`
- 8 `HPTBW.scaledK.eq_1`
- 8 `HPTBW.unpack_R_square_neg_two`
- 8 `HPTBW.unpack_R_square_two`
- 8 `HPTBW.unpack_square`
- 9 `HPTBW.carrier_symbol_two`
- 9 `HPTBW.unpack_square._proof_1_1`
- 9 `HPTBW.unpack_square._proof_1_2`
- 9 `HPTBW.unpack_square._proof_1_3`
- 9 `HPTBW.unpack_square._proof_1_4`
- 9 `HPTBW.unpack_square._proof_1_5`
- 9 `HPTBW.unpack_square._proof_1_6`
- 9 `_private.HPTBW.CarrierSquares.0.HPTBW.square_smul`

## [HPTBW.Drift](../../../../HPTBW/Instability/Quadratic/Drift.lean)

- 6 `HPTBW.drift_m`
- 6 `HPTBW.drift_n`
- 7 `HPTBW.dispersion_derivative`
- 8 `_private.HPTBW.Drift.0.HPTBW.wave_sq_scaledK`

## [HPTBW.Limits](../../../../HPTBW/Instability/Quadratic/Limits.lean)

- 6 `HPTBW.Paper.finish`

## [HPTBW.Second](../../../../HPTBW/Stokes/Second.lean)

- 6 `HPTBW.secondEta`
- 6 `HPTBW.secondFlow`
- 6 `HPTBW.secondSpeed`
- 6 `HPTBW.second_m`
- 6 `HPTBW.second_n`
- 6 `HPTBW.second_speed`
- 7 `HPTBW.unpack_wc_V`
- 7 `_private.HPTBW.Second.0.HPTBW.second_real`
- 7 `_private.HPTBW.Second.0.HPTBW.second_values`
- 8 `_private.HPTBW.Second.0.HPTBW.second_profile`

## [HPTBW.SpectralFamily](../../../../HPTBW/Reduction/SpectralFamily.lean)

- 6 `HPTBW.spectral_family`
- 7 `HPTBW.spectral_family._abel_1_1`
- 7 `_private.HPTBW.SpectralFamily.0.HPTBW.real_families`
- 7 `_private.HPTBW.SpectralFamily.0.HPTBW.refl_slope`
- 7 `_private.HPTBW.SpectralFamily.0.HPTBW.symbol_derivs`
- 8 `HPTBW.differentiable_scaledK`
- 8 `_private.HPTBW.SpectralFamily.0.HPTBW.entry_deriv`

## [HPTBW.Gap](../../../../HPTBW/Reduction/Gap.lean)

- 7 `HPTBW.blockInv`
- 8 `HPTBW.blockApply`
- 8 `HPTBW.blockInv_bound`
- 8 `HPTBW.blockInv_shiftedBlock`
- 8 `HPTBW.modeGap`
- 8 `HPTBW.shiftedBlock`
- 9 `HPTBW.modeGap.eq_1`
- 9 `HPTBW.modeGap_zero_iff`
- 9 `HPTBW.shiftedBlock_blockInv`
- 9 `HPTBW.uniform_gap`
- 9 `_private.HPTBW.Gap.0.HPTBW.blockApply_est`
- 9 `_private.HPTBW.Gap.0.HPTBW.block_inverse`
- 9 `_private.HPTBW.Gap.0.HPTBW.entry_bound`
- 9 `_private.HPTBW.Gap.0.HPTBW.wave_lt_one`
- 10 `HPTBW.modeGap_large`
- 10 `HPTBW.uniform_gap._proof_1_1`
- 10 `HPTBW.wave_sq_all`

## [HPTBW.AnalyticDet](../../../../HPTBW/Reduction/AnalyticDet.lean)

不在此证明项的传递闭包中。

## [HPTBW.AnalyticSplit](../../../../HPTBW/Reduction/AnalyticSplit.lean)

不在此证明项的传递闭包中。

## [HPTBW.Complement](../../../../HPTBW/Reduction/Complement.lean)

不在此证明项的传递闭包中。

## [HPTBW.EvenRoot](../../../../HPTBW/Instability/Quadratic/EvenRoot.lean)

不在此证明项的传递闭包中。

## [HPTBW.Fourier](../../../../HPTBW/Foundations/Fourier.lean)

不在此证明项的传递闭包中。

## [HPTBW.Mirror](../../../../HPTBW/Instability/Quadratic/Mirror.lean)

不在此证明项的传递闭包中。

## [HPTBW.Parity](../../../../HPTBW/Instability/Quadratic/Parity.lean)

不在此证明项的传递闭包中。

## [HPTBW.QuarticBound](../../../../HPTBW/Instability/Quadratic/QuarticBound.lean)

不在此证明项的传递闭包中。

## [HPTBW.Reverse](../../../../HPTBW/Reduction/Reverse.lean)

不在此证明项的传递闭包中。

## [HPTBW.SpectralPair](../../../../HPTBW/Instability/Quadratic/SpectralPair.lean)

不在此证明项的传递闭包中。
