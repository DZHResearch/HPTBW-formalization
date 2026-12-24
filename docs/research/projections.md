# 共振投影

范围为加权 Fourier 空间上的双模态注入、对偶坐标与消去恒等式。依赖 BaseInverse 的 pairAt 和 baseProj、Schur 的 Two、CarrierSquares 的 unpack_wc_phi 及其导入的 Endpoints 与 Weight。两个坐标依次对应 −2 和 0。注入乘权，取坐标除权，投影采用斜率给出的对偶向量。
- J_apply、pairAt_V 已通过初次检查。unpack_V 在非共振模态清分母后剩下零乘权重，补充零乘法化简。
- unpack_V 已验证 −2、0 及其余全部整数模态。JV、VJ 首次编译中 norm_num 已拆分有序对，改为直接处理两个标量等式。
- JV、T0V、JT0 已通过检查，均使用 endpoints 的左右核关系。VJ 在 j=0 由 wt 0=1 直接化简完成，移除多余分支。
- VJ、JN1V 已通过。利用 unpack_wc_phi 的平移公式，检查 −3、−1、1 三个中间位置为空。
- 在迁移后目录用 Lean 4.36 直接编译 HPTBW/Reduction/Projections.lean，退出码 0。unpack_V、J_apply、JV、VJ、T0V、JT0、JN1V 的传递公理均为 propext、Classical.choice、Quot.sound。
- 独立导入 Projections 后，以 T0 + V.comp J 实例化 stabil_isUnit，标准三公理，编译退出码 0。
