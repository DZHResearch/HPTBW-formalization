import HPTBW.Instability.Quadratic.Main

open HPTBW HPTBW.Paper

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

#check @HPTBW.Paper.p1
#print HPTBW.Paper.p1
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
