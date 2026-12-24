import HPTBW.Instability.Quintic.FiveAlgebra

/-!
# Fifth-order identities in the first column (p = 3)
-/

noncomputable section
open Finset
namespace HPTBW.Five
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

open Raw
set_option maxHeartbeats 18000000

theorem idc0h3i1 (a : ℝ) (ha : 0 < a) : c0h3i1 a =
    v714 a := by
  simp only [c0h3i1,c0r0i0,c0r1i1,c0r1im1,c0r2i0,c0r2i2,idc0h1im1 a ha,idc0h1i1 a ha,idc0h2i2 a ha,idc0L3i3 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v5,v6,v11,v30,v31,v32,v33,v34,v35,v36,v38,v39,v40,v45,v57,v149,v167,v221,v222,v223,v224,v226,v227,v228,v232,v233,v271,v272,v274,v278,v296,v318,v432,v440,v453,v454,v455,v456,v458,v459,v460,v464,v465,v469,v472,v539,v540,v541,v542,v614,v615,v616,v617,v629,v630,v631,v632,v633,v634,v635,v638,v639,v658,v659,v660,v661,v662,v663,v664,v665,v666,v667,v668,v669,v670,v671,v672,v673,v674,v675,v676,v677,v678,v679,v680,v681,v682,v683,v684,v685,v686,v687,v688,v689,v690,v691,v692,v693,v694,v695,v696,v697,v698,v699,v700,v701,v702,v703,v704,v705,v706,v707,v708,v709,v710,v711,v712,v713,v714]
  push_cast
  ring

theorem idc0h4i2 (a : ℝ) (ha : 0 < a) : c0h4i2 a =
    v782 a := by
  simp only [c0h4i2,c0r0i0,c0r1i1,c0r1im1,c0r2i0,c0r2i2,c0r3i1,c0r3i3,idc0h1im1 a ha,idc0h1i1 a ha,idc0h2i2 a ha,idc0L3i3 a ha,idc0h3i1 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v5,v6,v11,v30,v31,v32,v33,v34,v35,v36,v38,v39,v40,v45,v47,v57,v64,v65,v66,v67,v68,v69,v70,v72,v73,v74,v75,v76,v77,v78,v81,v82,v83,v149,v167,v221,v222,v223,v224,v226,v227,v228,v232,v233,v271,v272,v274,v278,v296,v344,v366,v429,v430,v431,v432,v433,v434,v435,v437,v438,v439,v440,v441,v442,v446,v447,v448,v449,v458,v459,v460,v464,v465,v479,v482,v486,v487,v488,v489,v490,v491,v492,v505,v517,v539,v540,v541,v542,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v606,v607,v608,v609,v610,v614,v615,v616,v617,v629,v630,v631,v632,v633,v634,v635,v638,v639,v643,v644,v645,v646,v717,v718,v719,v720,v721,v722,v723,v724,v725,v726,v727,v728,v729,v730,v731,v732,v733,v734,v735,v736,v737,v738,v739,v740,v741,v742,v743,v744,v745,v746,v747,v748,v749,v750,v751,v752,v753,v754,v755,v756,v757,v758,v759,v760,v761,v762,v763,v764,v765,v766,v767,v768,v769,v770,v771,v772,v773,v774,v775,v776,v777,v778,v779,v780,v781,v782]
  push_cast
  ring

theorem idc0h4i4 (a : ℝ) (ha : 0 < a) : c0h4i4 a =
    v811 a := by
  simp only [c0h4i4,c0r0i0,c0r1i1,c0r2i2,c0r3i3,idc0h1im1 a ha,idc0h1i1 a ha,idc0h2i2 a ha,idc0L3i3 a ha,idc0h3i1 a ha,idc0h4i2 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v6,v11,v30,v35,v38,v45,v47,v57,v64,v69,v72,v81,v92,v93,v94,v96,v97,v149,v406,v429,v430,v431,v432,v433,v434,v435,v437,v438,v439,v440,v441,v442,v446,v447,v448,v449,v453,v454,v455,v456,v458,v459,v460,v464,v465,v505,v517,v552,v553,v554,v555,v556,v557,v558,v559,v561,v562,v563,v564,v565,v566,v567,v571,v572,v573,v574,v575,v785,v786,v787,v788,v789,v790,v791,v792,v793,v794,v795,v796,v797,v798,v799,v800,v801,v802,v803,v804,v805,v806,v807,v808,v809,v810,v811]
  push_cast
  ring

theorem idc0L5i3 (a : ℝ) (ha : 0 < a) : c0L5i3 a =
    v814 a := by
  simp only [c0L5i3,c0r0i0,c0r1i1,c0r1im1,c0r2i0,c0r2i2,c0r3i1,c0r3i3,c0r4i2,c0r4i4,idc0h1im1 a ha,idc0h1i1 a ha,idc0h2i2 a ha,idc0L3i3 a ha,idc0h3i1 a ha,idc0h4i2 a ha,idc0h4i4 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v5,v6,v11,v30,v31,v32,v33,v34,v35,v36,v38,v39,v40,v45,v47,v57,v64,v65,v66,v67,v68,v69,v70,v72,v73,v74,v75,v76,v77,v78,v81,v82,v83,v92,v93,v94,v96,v97,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v126,v127,v128,v129,v130,v131,v132,v133,v134,v137,v138,v139,v140,v141,v142,v143,v146,v147,v148,v149,v167,v207,v271,v272,v274,v278,v296,v344,v358,v359,v360,v361,v362,v363,v364,v398,v399,v400,v401,v402,v403,v404,v432,v436,v437,v438,v439,v440,v441,v442,v445,v446,v447,v448,v449,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463,v464,v465,v466,v467,v468,v500,v501,v502,v503,v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545,v546,v547,v548,v549,v550,v551,v552,v553,v554,v555,v556,v557,v558,v559,v560,v561,v562,v563,v564,v565,v566,v567,v568,v569,v570,v571,v572,v573,v574,v575,v576,v577,v578,v588,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v604,v605,v606,v607,v608,v609,v610,v611,v612,v613,v614,v615,v616,v617,v618,v619,v620,v621,v622,v623,v624,v625,v626,v627,v628,v629,v630,v631,v632,v633,v634,v635,v636,v637,v638,v639,v640,v641,v642,v643,v644,v645,v646,v647,v648,v649,v650,v651,v652,v653,v654,v655,v656,v657,v715,v716,v783,v784,v812,v813,v814]
  push_cast
  ring

end HPTBW.Five
