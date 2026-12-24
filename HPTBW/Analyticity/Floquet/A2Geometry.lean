import HPTBW.Analyticity.Floquet.A2Statement

/-!
# Analyticity of the endpoints and the peak

See `analytic_edges` and `analytic_peak`.
-/

noncomputable section
open Filter Topology Set
namespace HPTBW.Island.Shape
variable {ν L D B C : ℝ} {h d : Field2} (s : Shape ν L D B C h d)
include s

private theorem edge_root (z : ℝ) (hz : z = ν-L ∨ z = ν+L) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ a 0 = z ∧ ∀ᶠ e in 𝓝 (0:ℝ), d (e,a e) = 0 := by
  have hl := s.len
  have h0 : d (0,z) = 0 := by
    rw [s.d0]
    rcases hz with rfl|rfl
    · rw [show (ν-L-ν)/L = -1 by field_simp; ring]; norm_num
    · rw [show (ν+L-ν)/L = 1 by field_simp; ring]; norm_num
  have ne : deriv (sectionAt d 0) z ≠ 0 := by
    rw [s.slope]
    have ht : z-ν ≠ 0 := by rcases hz with rfl|rfl <;> linarith
    have hw := s.width
    simp [ht,hl.ne',hw.ne']
  obtain ⟨a,ha,hz',he,_⟩ := General.analyticRoot_slice d 0 z _ ne h0 (s.ad z)
    (differentiableAt_of_deriv_ne_zero ne).hasDerivAt
  exact ⟨a,ha,hz',he⟩

theorem analytic_edges :
    ∃ a b : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧
      a 0 = ν-L ∧ b 0 = ν+L ∧ ∀ᶠ e in 𝓝 (0:ℝ), Edges ν L (sectionAt d e) (a e) (b e) := by
  have hl := s.len
  obtain ⟨a,ha,ha0,ea⟩ := s.edge_root _ (.inl rfl)
  obtain ⟨b,hb,hb0,eb⟩ := s.edge_root _ (.inr rfl)
  obtain ⟨u,v,he⟩ := s.edges
  refine ⟨a,b,ha,hb,ha0,hb0,?_⟩
  filter_upwards [he,ea,eb,ha.continuousAt.eventually (Ioo_mem_nhds
    (show ν-2*L < a 0 by linarith) (show a 0 < ν by linarith)),
    hb.continuousAt.eventually (Ioo_mem_nhds (show ν < b 0 by linarith)
      (show b 0 < ν+2*L by linarith))] with e q za zb ma mb
  have aeq := (q.2.2.2.2 (a e) ⟨ma.1.le,by linarith [ma.2]⟩).2.mp za
  have beq := (q.2.2.2.2 (b e) ⟨by linarith [mb.1],mb.2.le⟩).2.mp zb
  rw [aeq.resolve_right (ma.2.trans q.2.2.1).ne,beq.resolve_left (q.2.1.trans mb.1).ne']
  exact q

private theorem analytic_slope (t : ℝ) :
    AnalyticAt ℝ (fun p : Plane => deriv (sectionAt d p.1) p.2) (0,t) := by
  apply (((ContinuousLinearMap.apply ℝ ℝ ((0,1):Plane)).analyticAt _).comp (s.ad t).fderiv).congr
  filter_upwards [(s.ad t).eventually_analyticAt] with p hp
  have hd : HasDerivAt (fun r : ℝ => (p.1,r)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm

theorem analytic_peak :
    ∃ m : ℝ → ℝ, AnalyticAt ℝ m 0 ∧ m 0 = ν ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      let I := Icc (ν-2*L) (ν+2*L)
      m e ∈ I ∧ 0 < d (e,m e) ∧ ∀ t ∈ I, t ≠ m e → d (e,t) < d (e,m e) := by
  let F := fun p : Plane => deriv (sectionAt d p.1) p.2
  let k := -(2*C^2/L^2)
  have hl := s.len
  have hw := s.width
  have hk : k < 0 := neg_neg_of_pos (by positivity)
  have base : sectionAt F 0 = fun t => k*(t-ν) := by
    funext t
    change deriv (sectionAt d 0) t = _
    rw [s.slope]
    unfold k
    ring
  have hd (t : ℝ) : HasDerivAt (sectionAt F 0) k t := by
    rw [base]
    simpa using (((hasDerivAt_id' t).sub_const ν).const_mul k)
  obtain ⟨m,hm,hm0,hz,_⟩ := General.analyticRoot_slice F 0 ν k hk.ne
    (show sectionAt F 0 ν = 0 by simp [base]) (s.analytic_slope ν) (hd ν)
  have hanti := anti (a := ν-2*L) (b := ν+2*L) (f := F) s.analytic_slope
    (fun t _ => by rw [(hd t).deriv]; exact hk)
  have hpos : ContinuousAt (fun e => d (e,m e)) 0 :=
    (show ContinuousAt d (0,m 0) by rw [hm0]; exact (s.ad ν).continuousAt).comp
      (f := fun e => (e,m e)) (continuousAt_id.prodMk_nhds hm.continuousAt)
  refine ⟨m,hm,hm0,?_⟩
  filter_upwards [hz,hanti,slice_cont (a := ν-2*L) (b := ν+2*L) s.ad,
    hm.continuousAt.eventually (Icc_mem_nhds (show ν-2*L < m 0 by linarith)
      (show m 0 < ν+2*L by linarith)),hpos.eventually (lt_mem_nhds
      (show 0 < d (0,m 0) by simpa [hm0,s.d0] using sq_pos_of_pos hw))]
    with e z anti' hc mem pos
  change sectionAt F e (m e) = 0 at z
  refine ⟨mem,pos,?_⟩
  intro t ht ne
  rcases ne.lt_or_gt with lt|gt
  · have sub := Icc_subset_Icc ht.1 mem.2
    have inc := strictMonoOn_of_deriv_pos (convex_Icc t (m e)) (hc.mono sub) (by
      intro y hy
      rw [interior_Icc] at hy
      exact z ▸ anti' (sub (Ioo_subset_Icc_self hy)) mem hy.2)
    exact inc (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt
  have sub := Icc_subset_Icc mem.1 ht.2
  have dec := strictAntiOn_of_deriv_neg (convex_Icc (m e) t) (hc.mono sub) (by
    intro y hy
    rw [interior_Icc] at hy
    exact z ▸ anti' mem (sub (Ioo_subset_Icc_self hy)) hy.1)
  exact dec (left_mem_Icc.mpr gt.le) (right_mem_Icc.mpr gt.le) gt

end HPTBW.Island.Shape
