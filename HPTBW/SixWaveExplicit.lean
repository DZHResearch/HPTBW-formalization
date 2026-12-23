import HPTBW.SixWaveStatic

/-! Only wave coefficients with n-j equal to 0 or 2 enter the fourth
collision through order six. Evaluate these in the full wave recursion.
Parity and Fourier support eliminate every unused input. -/
noncomputable section
namespace HPTBW.Six
open P4 Five Finset
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] etaC velC tauC

private theorem waveIcc1 : Icc (-1:ℤ) 1 = {-1, 0, 1} := by
  ext i
  simp
  omega

private theorem waveIcc2 : Icc (-2:ℤ) 2 = {-2, -1, 0, 1, 2} := by
  ext i
  simp
  omega

private theorem waveIcc3 : Icc (-3:ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by
  ext i
  simp
  omega

private theorem waveIcc4 : Icc (-4:ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by
  ext i
  simp
  omega

private theorem waveIcc5 : Icc (-5:ℤ) 5 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by
  ext i
  simp
  omega

theorem profile11 (a : ℝ) (ha : 0 < a) : etaC a 1 1 = node3 a := by
  norm_num [etaC_one,node3,node2,node1,node0]

theorem speed11 (a : ℝ) (ha : 0 < a) : velC a 1 1 = node3 a := by
  norm_num [velC_one,node3,node2,node1,node0]

theorem profile31 (a : ℝ) (ha : 0 < a) : etaC a 3 1 = 0 := by
  rw [etaC_carrier a 3 (.inl rfl)]
  norm_num

private theorem source22 (a : ℝ) (ha : 0 < a) :
    evaC a 2 2 = node4 a ∧ vvaC a 2 2 = node4 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,
    etaC_one,velC_one,etaC_neg,velC_neg]
  norm_num [node4,node3,node2,node1,node0]

theorem profile22 (a : ℝ) (ha : 0 < a) : etaC a 2 2 = node20 a := by
  have h := etaC_off a 2 (j:=2) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source22 a ha).1,(source22 a ha).2,waveStat2 a ha]
  norm_num [node20,node19,node18,node17,node6,node5,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]

theorem speed22 (a : ℝ) (ha : 0 < a) : velC a 2 2 = node22 a := by
  rw [velC_eq,profile22 a ha,(source22 a ha).1]
  simp only [node22,node21,sub_eq_add_neg,zero_add]

private theorem source20 (a : ℝ) (ha : 0 < a) :
    evaC a 2 0 = node101 a ∧ vvaC a 2 0 = node101 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,
    etaC_one,velC_one,etaC_neg,velC_neg]
  norm_num [node101,node4,node3,node2,node1,node0]

theorem profile20 (a : ℝ) (ha : 0 < a) : etaC a 2 0 = node109 a := by
  have h := etaC_off a 2 (j:=0) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source20 a ha).1,(source20 a ha).2,waveStat0 a ha]
  norm_num [node109,node108,node107,node106,node103,node102,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]

theorem speed20 (a : ℝ) (ha : 0 < a) : velC a 2 0 = node111 a := by
  rw [velC_eq,profile20 a ha,(source20 a ha).1]
  simp only [node111,node110,sub_eq_add_neg,zero_add]

private theorem source33 (a : ℝ) (ha : 0 < a) :
    evaC a 3 3 = node25 a ∧ vvaC a 3 3 = node27 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node27,node26,node25,node24,node23,node3,node2,node1,node0]

theorem profile33 (a : ℝ) (ha : 0 < a) : etaC a 3 3 = node42 a := by
  have h := etaC_off a 3 (j:=3) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source33 a ha).1,(source33 a ha).2,waveStat3 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node42,node41,node40,node39,node29,node28,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]

theorem speed33 (a : ℝ) (ha : 0 < a) : velC a 3 3 = node44 a := by
  rw [velC_eq,profile33 a ha,(source33 a ha).1]
  simp only [node44,node43,sub_eq_add_neg,zero_add]

private theorem source31 (a : ℝ) (ha : 0 < a) :
    evaC a 3 1 = node116 a ∧ vvaC a 3 1 = node119 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node119,node118,node117,node116,node115,node114,node113,node112,node26,node24,node23,node3,node2,node1,node0]
  constructor <;> ring

theorem profileT (a : ℝ) (ha : 0 < a) : tauC a 2 = node123 a := by
  rw [tauC_succ a 1,(source31 a ha).1,(source31 a ha).2]
  norm_num [node123,node122,node121,node120,node2,node1]
  ring

theorem speed31 (a : ℝ) (ha : 0 < a) : velC a 3 1 = node124 a := by
  rw [velC_eq,profile31 a ha,(source31 a ha).1]
  simp only [node124,sub_eq_add_neg,zero_add]

private theorem source44 (a : ℝ) (ha : 0 < a) :
    evaC a 4 4 = node49 a ∧ vvaC a 4 4 = node53 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,waveIcc3,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node53,node52,node51,node50,node49,node48,node47,node46,node45,node3,node2,node1,node0]

theorem profile44 (a : ℝ) (ha : 0 < a) : etaC a 4 4 = node68 a := by
  have h := etaC_off a 4 (j:=4) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source44 a ha).1,(source44 a ha).2,waveStat4 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node68,node67,node66,node65,node55,node54,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]

theorem speed44 (a : ℝ) (ha : 0 < a) : velC a 4 4 = node70 a := by
  rw [velC_eq,profile44 a ha,(source44 a ha).1]
  simp only [node70,node69,sub_eq_add_neg,zero_add]

private theorem source42 (a : ℝ) (ha : 0 < a) :
    evaC a 4 2 = node131 a ∧ vvaC a 4 2 = node138 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,waveIcc3,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node138,node137,node136,node135,node134,node133,node132,node131,node130,node129,node128,node127,node126,node125,node52,node48,node45,node3,node2,node1,node0]
  constructor <;> ring

theorem profile42 (a : ℝ) (ha : 0 < a) : etaC a 4 2 = node144 a := by
  have h := etaC_off a 4 (j:=2) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source42 a ha).1,(source42 a ha).2,waveStat2 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node144,node143,node142,node141,node140,node139,node19,node18,node17,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]
  left; ring

theorem speed42 (a : ℝ) (ha : 0 < a) : velC a 4 2 = node146 a := by
  rw [velC_eq,profile42 a ha,(source42 a ha).1]
  simp only [node146,node145,sub_eq_add_neg,zero_add]

private theorem source55 (a : ℝ) (ha : 0 < a) :
    evaC a 5 5 = node77 a ∧ vvaC a 5 5 = node83 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,waveIcc3,waveIcc4,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node83,node82,node81,node80,node79,node78,node77,node76,node75,node74,node73,node72,node71,node3,node2,node1,node0]

theorem profile55 (a : ℝ) (ha : 0 < a) : etaC a 5 5 = node98 a := by
  have h := etaC_off a 5 (j:=5) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source55 a ha).1,(source55 a ha).2,waveStat5 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node98,node97,node96,node95,node85,node84,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]

theorem speed55 (a : ℝ) (ha : 0 < a) : velC a 5 5 = node100 a := by
  rw [velC_eq,profile55 a ha,(source55 a ha).1]
  simp only [node100,node99,sub_eq_add_neg,zero_add]

private theorem source53 (a : ℝ) (ha : 0 < a) :
    evaC a 5 3 = node157 a ∧ vvaC a 5 3 = node168 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,waveIcc3,waveIcc4,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,profile55 a ha,speed55 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node168,node167,node166,node165,node164,node163,node162,node161,node160,node159,node158,node157,node156,node155,node154,node153,node152,node151,node150,node149,node148,node147,node82,node76,node71,node3,node2,node1,node0]
  constructor <;> ring

theorem profile53 (a : ℝ) (ha : 0 < a) : etaC a 5 3 = node174 a := by
  have h := etaC_off a 5 (j:=3) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source53 a ha).1,(source53 a ha).2,waveStat3 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,profile55 a ha,speed55 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node174,node173,node172,node171,node170,node169,node41,node40,node39,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]
  left; ring

theorem speed53 (a : ℝ) (ha : 0 < a) : velC a 5 3 = node176 a := by
  rw [velC_eq,profile53 a ha,(source53 a ha).1]
  simp only [node176,node175,sub_eq_add_neg,zero_add]

private theorem source64 (a : ℝ) (ha : 0 < a) :
    evaC a 6 4 = node193 a ∧ vvaC a 6 4 = node209 a := by
  norm_num [evaC,vvaC,waveMul,sum_range_succ,waveIcc1,waveIcc2,waveIcc3,waveIcc4,waveIcc5,
    etaC_one,velC_one,etaC_neg,velC_neg]
  simp (disch := decide) only [etaC_parity,velC_parity,etaC_out,velC_out,
    profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,profile55 a ha,speed55 a ha,profile53 a ha,speed53 a ha,zero_mul,mul_zero,add_zero,zero_add]
  norm_num [node209,node208,node207,node206,node205,node204,node203,node202,node201,node200,node199,node198,node197,node196,node195,node194,node193,node192,node191,node190,node189,node188,node187,node186,node185,node184,node183,node182,node181,node180,node179,node178,node177,node3,node2,node1,node0]
  constructor <;> ring

theorem profile64 (a : ℝ) (ha : 0 < a) : etaC a 6 4 = node215 a := by
  have h := etaC_off a 6 (j:=4) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,(source64 a ha).1,(source64 a ha).2,waveStat4 a ha]
  simp (disch := decide) only [tauC_odd,etaC_out,profile31 a ha,profile22 a ha,speed22 a ha,profile20 a ha,speed20 a ha,profile33 a ha,speed33 a ha,profileT a ha,speed31 a ha,profile44 a ha,speed44 a ha,profile42 a ha,speed42 a ha,profile55 a ha,speed55 a ha,profile53 a ha,speed53 a ha,
    zero_mul,mul_zero,zero_add,add_zero]
  norm_num [node215,node214,node213,node212,node211,node210,node67,node66,node65,node2,node1,node0,div_eq_mul_inv,sub_eq_add_neg,add_comm (1:ℝ)]
  left; ring

theorem speed64 (a : ℝ) (ha : 0 < a) : velC a 6 4 = node217 a := by
  rw [velC_eq,profile64 a ha,(source64 a ha).1]
  simp only [node217,node216,sub_eq_add_neg,zero_add]

end HPTBW.Six
