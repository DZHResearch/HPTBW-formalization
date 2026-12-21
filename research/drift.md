# 漂移导数与两个共振投影

目标为 HPTBW.drift_m 和 HPTBW.drift_n。沿用 q = x − j 与 s = x + w(x)。在 q > 0 上对 w(q)² = q²K(q) 求导，从而 2qw(q)w′(q) = 2w(q)² + q³K′(q)。用两个共振方向分别代入 ρ = −w(x)/x 和 ρ = w(x+2)/(x+2)。

依赖 HPTBW.SpectralFamily 的 differentiable_scaledK、HPTBW.Resonance 的 wave_deriv_pos 和 wave_sq，以及 HPTBW.Harmonic 引入的 scaledK 和斜率定义。仅需在正半轴局部求导。

dispersion_derivative、drift_m、drift_n 已编译，并用于 Direct.direct 的两行。漂移项采用输出波数，两个系数分别为 −1−w′(x) 和 −1+w′(x+2)。
