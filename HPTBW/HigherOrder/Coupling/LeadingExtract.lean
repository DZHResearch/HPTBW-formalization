import HPTBW.HigherOrder.Coupling.LeadingRows

/-!
# Extraction of the leading coupling from jets

See `coupling_jet` and `coupling_limit`.
-/
noncomputable section
namespace HPTBW.General.Leading.Path
open Five Paper Filter Topology
set_option maxHeartbeats 1400000
variable {a : ℝ} {p : ℕ} {Y : YType} (c : Path)
    (v : AllOp.Col p a (loc p a) Y 0)
    (ha : 0 < a) (hp : 4 ≤ p) (hy : Germ a Y)

private theorem plus {f g : Two → ℂ} (hf : AnalyticAt ℂ f (0,0)) (hg : AnalyticAt ℂ g (0,0)) :
    AnalyticAt ℂ (fun p => f p + g p) (0,0) := hf.add hg
private theorem minus {f g : Two → ℂ} (hf : AnalyticAt ℂ f (0,0)) (hg : AnalyticAt ℂ g (0,0)) :
    AnalyticAt ℂ (fun p => f p - g p) (0,0) := hf.sub hg

private theorem algebra2 {l k u h r N A B C D E R : ℂ}
    (hl : l = 1-u) (ht : r = h - (u*h+A+B+C))
    (hb : R = k*h+D-r+(u*r+E)+N) :
    r = l*h-(A+B+C) ∧ R = (k-l^2)*h+l*(A+B+C)+D+E+N := by
  rw [hl,hb,ht]
  constructor <;> ring

include ha hp hy
theorem extract :
    ∃ w : Column (physical p a) a p, ∀ n, w.R n p = jet n (c.residual v p) 0 := by
  have hx := (loc_spec (show 1 < (p:ℝ) by exact_mod_cast (show 1 < p by omega)) ha).1
  let x := loc p a
  let h := c.H v
  let r := c.V v
  let A := fun k i => jet k (c.U a x i) 0
  let B := fun k i => jet k (c.K a x Y i) 0
  have hh := c.ah v
  have hr := c.ar v
  have hu := c.u_an a hx
  have hk := c.k_an ha hx hy
  have hV := vel_an hy 0
  have hH := eta_an hy 0
  have cvH := convolution hV hh (velC a) (fun n => jet_vel ha hy n 0)
    (velC_zero a) (velC_out a) (velC_neg a)
  have cvR := convolution hV hr (velC a) (fun n => jet_vel ha hy n 0)
    (velC_zero a) (velC_out a) (velC_neg a)
  have ceR := convolution hH hr (etaC a) (fun n => jet_eta ha hy n 0)
    (etaC_zero a) (etaC_out a) (etaC_neg a)
  have eq (n i : ℕ) :
      modes r n i = ((physical p a).L i:ℂ)*modes h n i -
        (diagonal A (modes h) n i + convol (velC a) (modes h) n i + convol (etaC a) (modes r) n i) ∧
      jet n (c.residual v i) 0 = ((physical p a).D i:ℂ)*modes h n i +
        ((physical p a).L i:ℂ)*(diagonal A (modes h) n i + convol (velC a) (modes h) n i +
         convol (etaC a) (modes r) n i) + diagonal B (modes h) n i + diagonal A (modes r) n i +
           convol (velC a) (modes r) n i := by
    let j := -(i:ℤ)
    have ah' := unpack_an j hh
    have ar' := unpack_an j hr
    have uh : AnalyticAt ℂ (fun t => c.U a x i t * unpack (h t) j) (0,0) := (hu i).mul ah'
    have ur : AnalyticAt ℂ (fun t => c.U a x i t * unpack (r t) j) (0,0) := (hu i).mul ar'
    have kh : AnalyticAt ℂ (fun t => c.K a x Y i t * unpack (h t) j) (0,0) := (hk i).mul ah'
    have vh := unpack_an j (wave_wc_an hV hh)
    have vr := unpack_an j (wave_wc_an hV hr)
    have er := unpack_an j (wave_wc_an hH hr)
    have e := jet_congr_real n ar' (minus ah' (plus (plus uh vh) er))
      ((c.equations v hx i).mono fun _ e => e.1)
    have f := jet_congr_real n (c.residual_an v hx i) (plus (plus (minus kh ar') ur) vr)
      ((c.equations v hx i).mono fun _ e => e.2.1)
    rw [jet_sub n ah' (plus (plus uh vh) er),jet_add n (plus uh vh) er,jet_add n uh vh,
      jet_unpack _ _ hr,jet_unpack _ _ hh,multiplier_jet hh hu,cvH,ceR] at e
    rw [jet_add n (plus (minus kh ar') ur) vr,jet_add n (minus kh ar') ur,jet_sub n kh ar',
      jet_unpack _ _ hr,multiplier_jet hh hk,multiplier_jet hr hu,cvR] at f
    have hl : ((physical p a).L i:ℂ) = 1 - c.U a x i (0,0) := by
      simp only [physical,U,AllOp.freq,atPt,qi,c.x0,c.z0,add_zero,x]
      push_cast
      rfl
    have hd : ((physical p a).D i:ℂ) = c.K a x Y i (0,0) - ((physical p a).L i:ℂ)^2 := by
      simp only [K,c.x0,show tau Y (0,0) = 1 by simp [tau,C],one_mul]
      rw [show Six.shiftedK a (x+i) 0 = (scaledK a (x+i):ℂ) by
        simpa using Six.shiftedK_real a (x+i) 0]
      simp only [physical,scaledK,x,Complex.ofReal_sub,Complex.ofReal_pow]
    rw [hd]
    exact algebra2 hl e f
  refine ⟨⟨modes h,modes r,fun n i => jet n (c.residual v i) 0,A,B,
      fun n i => (eq n i).1,fun n i => (eq n i).2,?_,?_,?_⟩,fun _ => rfl⟩
  · have e := ((c.equations v hx 0).self_of_nhds).2.2
    simpa [modes,h] using e
  · intro n
    have he := (c.equations v hx p).mono fun _ e => e.2.2
    simp only [or_true,ite_true,ite_eq_right (show p ≠ 0 by omega)] at he
    have e := jet_congr_real n (unpack_an (-(p:ℤ)) hh) (analyticAt_const (v:=(0:ℂ))) he
    rw [jet_unpack _ _ hh,jet_const,ite_self] at e
    exact e
  · intro n i hi hip
    have he := (c.equations v hx i).mono fun _ e => e.2.2
    simp only [ite_eq_right (show ¬(i=0 ∨ i=p) by omega)] at he
    have e := jet_congr_real n (c.residual_an v hx i) (analyticAt_const (v:=(0:ℂ))) he
    rw [jet_const,ite_self] at e
    exact e

theorem coupling_jet :
    (∀ n < p, jet n (c.residual v p) 0 = 0) ∧
    jet p (c.residual v p) 0 = (force (physical p a) p:ℂ) := by
  obtain ⟨w,hw⟩ := c.extract v ha hp hy
  simp only [← hw]
  exact first ha hp w

theorem coupling_limit {b : ℝ → ℝ}
    (hb : ∀ᶠ e : ℝ in 𝓝 0, c.residual v p (e,0) = (b e:ℂ)) :
    Tendsto (fun e => b e / e^p) (𝓝[≠] 0) (𝓝 (force (physical p a) p)) := by
  obtain ⟨w,hw⟩ := c.extract v ha hp hy
  have hx := (loc_spec (show 1 < (p:ℝ) by exact_mod_cast (show 1 < p by omega)) ha).1
  exact central_limit ha hp ⟨w,_,c.residual_an v hx p,hb,hw⟩

end HPTBW.General.Leading.Path
