import HPTBW.Instability.Quintic.FiveWaveVel
import HPTBW.Instability.Quintic.FiveRawK
/-! Match the analytic wave coefficients to the real arithmetic expressions
used for the fifth-order spectral coupling. -/
noncomputable section
namespace HPTBW.Five
open Raw Finset
set_option maxHeartbeats 1200000
attribute [local irreducible] etaC velC tauC

private theorem rawFraction {k u w a : ℝ} (h : u = -w) :
    u / (1-k) = w * (k + v11 a)⁻¹ := by
  have ht : k + v11 a = -(1-k) := by norm_num [v11]; ring
  rw [ht,inv_neg,h,div_eq_mul_inv]
  ring

private theorem tau1 (a : ℝ) : tauC a 1 = 0 := tauC_odd a (by decide)
private theorem tau3 (a : ℝ) : tauC a 3 = 0 := tauC_odd a (by decide)

theorem profile20 (a : ℝ) (ha : 0 < a) : etaC a 2 0 = v14 a := by
  have h := etaC_off a 2 (j:=0) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,source20,stat0 a ha,v14,v13,v12]
  apply rawFraction
  norm_num [v8, v7, v6, v5, v4, v3, v2, v1, v0]

theorem profile22 (a : ℝ) (ha : 0 < a) : etaC a 2 2 = v29 a := by
  have h := etaC_off a 2 (j:=2) (by decide)
  norm_num [sum_range_succ] at h
  rw [h,source22,stat2 a ha,v29,v28,v27]
  apply rawFraction
  norm_num [v16, v15, v6, v4, v3, v2, v1, v0]

theorem profileT (a : ℝ) (ha : 0 < a) : tauC a 2 = -v46 a := by
  rw [tauC_succ a 1,source31,profile20 a ha,profile22 a ha]
  norm_num [v46, v45, v44, v43, v42, v41, v40, v39, v38, v37, v36,
    v35, v34, v33, v32, v31, v30, v6, v5, v4, v3, v2, v1,
    v0]
  ring

theorem profile33 (a : ℝ) (ha : 0 < a) : etaC a 3 3 = v63 a := by
  have h := etaC_off a 3 (j:=3) (by decide)
  norm_num [sum_range_succ,tau1] at h
  rw [h,source33,stat3 a ha,v63,v62,v61,profile22 a ha]
  apply rawFraction
  norm_num [v51, v50, v49, v48, v47, v41, v38, v35, v30, v6, v4,
    v3, v2, v1, v0]
  ring

private theorem transport22 (a : ℝ) (ha : 0 < a) :
    stat a 2 * etaC a 2 2 = etaC a 2 2 - 3/8 := by
  have h := etaC_off a 2 (j:=2) (by decide)
  norm_num [sum_range_succ] at h
  rw [source22] at h
  have h' := (eq_div_iff (stat_ne ha (j:=2) (by decide))).mp h
  linear_combination -h'

private theorem transport33 (a : ℝ) (ha : 0 < a) :
    stat a 3 * etaC a 3 3 = etaC a 3 3 - (3 * etaC a 2 2 / 2 - 1/4) := by
  have h := etaC_off a 3 (j:=3) (by decide)
  norm_num [sum_range_succ,tau1] at h
  rw [source33] at h
  have h' := (eq_div_iff (stat_ne ha (j:=3) (by decide))).mp h
  linear_combination -h'

theorem profile42 (a : ℝ) (ha : 0 < a) : etaC a 4 2 = v91 a := by
  have h := etaC_off a 4 (j:=2) (by decide)
  norm_num [sum_range_succ,tau1] at h
  rw [h,source42,mul_left_comm (stat a 2),transport22 a ha,stat2 a ha,
    profile20 a ha,profile22 a ha,profile33 a ha,profileT a ha,v91,v28,v27]
  apply rawFraction
  norm_num [v90, v89, v88, v87, v86, v85, v84, v83, v82, v81, v80,
    v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v69, v68,
    v67, v66, v65, v64, v47, v41, v40, v39, v38, v36, v35, v34,
    v33, v32, v31, v30, v16, v15, v6, v5, v4, v3, v2, v1,
    v0]
  ring

theorem profile44 (a : ℝ) (ha : 0 < a) : etaC a 4 4 = v113 a := by
  have h := etaC_off a 4 (j:=4) (by decide)
  have hz := etaC_out a (n:=2) (j:=4) (by decide)
  norm_num [sum_range_succ,tau1,hz] at h
  rw [h,source44,stat4 a ha,profile22 a ha,profile33 a ha,v113,v112,v111]
  apply rawFraction
  norm_num [v102, v101, v100, v99, v98, v97, v96, v95, v94, v93, v92,
    v84, v81, v72, v69, v64, v47, v41, v38, v35, v30, v6, v4,
    v3, v2, v1, v0]
  ring

theorem profile53 (a : ℝ) (ha : 0 < a) : etaC a 5 3 = v156 a := by
  have h := etaC_off a 5 (j:=3) (by decide)
  norm_num [sum_range_succ,tau1,tau3] at h
  rw [h,source53,mul_left_comm (stat a 3),transport33 a ha,stat3 a ha,
    profile20 a ha,profile22 a ha,profile33 a ha,profileT a ha,
    profile42 a ha,profile44 a ha,v156,v62,v61]
  apply rawFraction
  norm_num [v155, v154, v153, v152, v151, v150, v149, v148, v147, v146, v145,
    v144, v143, v142, v141, v140, v139, v138, v137, v136, v135, v134, v133,
    v132, v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, v121,
    v120, v119, v118, v117, v116, v115, v114, v97, v96, v94, v93, v92,
    v84, v83, v82, v81, v78, v77, v76, v75, v74, v73, v72, v70,
    v69, v68, v67, v66, v65, v64, v51, v50, v49, v48, v47, v41,
    v40, v39, v38, v36, v35, v34, v33, v32, v31, v30, v6, v5,
    v4, v3, v2, v1, v0]
  ring

end HPTBW.Five
