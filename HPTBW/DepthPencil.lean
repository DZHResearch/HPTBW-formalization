import HPTBW.DepthSpec
import HPTBW.DepthMultiplier
import HPTBW.AllOpUnique
import HPTBW.CubicSlope

/-! A bounded Fourier pencil jointly real analytic in depth, amplitude,
frequency and Bloch shift. The two deflated rows stay in the system. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {o : Params} {a : ℝ} {Y : Plane → Data.Jet W}

private theorem acomp {E B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {f : Params → B →L[ℂ] C} {g : Params → E →L[ℂ] B}
    (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o) :
    AnalyticAt ℝ (fun v => (f v).comp (g v)) o :=
  ((ContinuousLinearMap.compL ℂ E B C).analyticAt_bilinear _).restrictScalars.comp₂ hf hg

private theorem tile_an {A B K : Params → WOp} (ha : AnalyticAt ℝ A o)
    (hb : AnalyticAt ℝ B o) (hk : AnalyticAt ℝ K o) :
    AnalyticAt ℝ (fun u => tile (A u) (B u) (K u)) o := by
  have l : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.fst ℂ W W) o := analyticAt_const
  have r : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.snd ℂ W W) o := analyticAt_const
  have i : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.inl ℂ W W) o := analyticAt_const
  have j : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.inr ℂ W W) o := analyticAt_const
  exact (acomp i ((acomp ha l).add (acomp hb r))).add
    (acomp j ((acomp hk l).add (acomp ha r)))

theorem border_an {T : Params → WOp2} (ht : AnalyticAt ℝ T o) (p : ℕ) :
    AnalyticAt ℝ (fun u => border p (T u)) o := by
  have l : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.fst ℂ W W) o := analyticAt_const
  have r : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.snd ℂ W W) o := analyticAt_const
  have j : AnalyticAt ℝ (fun _ : Params => ContinuousLinearMap.inr ℂ W W) o := analyticAt_const
  have k : AnalyticAt ℝ (fun _ : Params => picks p) o := analyticAt_const
  exact ht.add (acomp j (acomp k (l.sub (acomp r ht))))

def pt (u : ℝ × Plane) : RealPt := (u.1,u.2.2,u.2.1)
def X (w : Params) := P3.loc w.1.1 + w.2.2
def E (w : Params) : ℂ := w.1.2
def freq (w : Params) : ℂ := (P3.loc w.1.1 + wave w.1.1 (P3.loc w.1.1) : ℝ) + (w.2.1 : ℂ)
def speed (Y : Plane → Data.Jet W) (w : Params) := 1 + E w * (Y w.1).1
def surface (Y : Plane → Data.Jet W) (w : Params) := E w • (phi + (Y w.1).2.1)
def velocity (Y : Plane → Data.Jet W) (w : Params) :=
  (speed Y w)⁻¹ • (E w • (phi + (Y w.1).2.2))
def flux (Y : Plane → Data.Jet W) (w : Params) :=
  ((speed Y w)^2)⁻¹ / (Real.tanh w.1.1 : ℂ)

def D (w : Params) : WOp := (X w:ℂ) • R - AllOp.N
def A (Y : Plane → Data.Jet W) (w : Params) :=
  freq w • R - D w + (D w).comp (wc (velocity Y w))
def B (Y : Plane → Data.Jet W) (w : Params) := D w + (D w).comp (wc (surface Y w))
def G (Y : Plane → Data.Jet W) (w : Params) :=
  flux Y w • (R.comp (tangent (w.1.1,X w)))
def pencil (Y : Plane → Data.Jet W) (w : Params) := tile (A Y w) (B Y w) (G Y w)

theorem X_an (ha : 0 < a) : AnalyticAt ℝ X ((a,0),0) :=
  by
    have h1 : AnalyticAt ℝ (fun w : Params => w.1.1) ((a,0),0) := analyticAt_fst.comp analyticAt_fst
    have h2 : AnalyticAt ℝ (fun w : Params => w.2.2) ((a,0),0) := analyticAt_snd.comp analyticAt_snd
    exact ((P3.loc_analytic ha).comp_of_eq h1 rfl).add h2

theorem pencil_an (ha : 0 < a) (hY : WaveFamily a Y) :
    AnalyticAt ℝ (pencil Y) ((a,0),0) := by
  let o : Params := ((a,0),0)
  have h1 : AnalyticAt ℝ (fun w : Params => w.1.1) o := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun w : Params => Y w.1) o := hY.1.comp (f:=Prod.fst) analyticAt_fst
  have he : AnalyticAt ℝ E o := (Complex.ofRealCLM.analyticAt _).comp
    (f:=fun w : Params => w.1.2) (analyticAt_snd.comp analyticAt_fst)
  have hs : AnalyticAt ℝ (speed Y) o :=
    analyticAt_const.add (he.mul (analyticAt_fst.comp hy))
  have hn : speed Y o ≠ 0 := by simp [speed,E,o]
  have hu : AnalyticAt ℝ (surface Y) o := he.smul
    (analyticAt_const.add (analyticAt_fst.comp (analyticAt_snd.comp hy)))
  have hv : AnalyticAt ℝ (velocity Y) o := (hs.inv hn).smul
    (he.smul (analyticAt_const.add (analyticAt_snd.comp (analyticAt_snd.comp hy))))
  have hl : AnalyticAt ℝ (fun w : Params => P3.loc w.1.1) o := (P3.loc_analytic ha).comp_of_eq h1 rfl
  have hw : AnalyticAt ℝ (fun w : Params => wave w.1.1 (P3.loc w.1.1)) o :=
    (General.wave_analytic ha (P3.loc_spec ha).1.1).comp_of_eq
      (f:=fun w : Params => (w.1.1,P3.loc w.1.1)) (h1.prod hl) rfl
  have hf : AnalyticAt ℝ freq o :=
    ((Complex.ofRealCLM.analyticAt _).comp (hl.add hw)).add
    ((Complex.ofRealCLM.analyticAt _).comp (f:=fun w : Params => w.2.1)
      (analyticAt_fst.comp analyticAt_snd))
  have hd : AnalyticAt ℝ D o :=
    (((Complex.ofRealCLM.analyticAt _).comp (X_an ha)).smul analyticAt_const).sub analyticAt_const
  have hA : AnalyticAt ℝ (A Y) o := ((hf.smul analyticAt_const).sub hd).add
    (acomp hd ((wc.analyticAt _).restrictScalars.comp hv))
  have hB : AnalyticAt ℝ (B Y) o := hd.add
    (acomp hd ((wc.analyticAt _).restrictScalars.comp hu))
  have hg : AnalyticAt ℝ (flux Y) o := ((hs.pow 2).inv (pow_ne_zero _ hn)).div
    ((Complex.ofRealCLM.analyticAt _).comp ((General.tanh_analytic a).comp_of_eq h1 rfl))
    (Complex.ofReal_ne_zero.mpr (tanh_pos ha).ne')
  have ht' : AnalyticAt ℝ (fun w : Params => tangent (w.1.1,X w)) o :=
    (tangent_an ha (P3.loc a)).comp_of_eq (f:=fun w : Params => (w.1.1,X w)) (h1.prod (X_an ha)) (by simp [o,X])
  exact tile_an hA hB (hg.smul (acomp (analyticAt_const (v:=R)) ht'))

private theorem unR (v : W) (j : ℤ) : unpack (R v) j = (weight j:ℂ)⁻¹ * unpack v j := by
  unfold unpack
  rw [R,multiplier_apply,mul_div_assoc]

private theorem unN (v : W) (j : ℤ) : unpack (AllOp.N v) j = (j:ℂ)/(weight j:ℂ) * unpack v j := by
  unfold unpack
  rw [AllOp.N,multiplier_apply,mul_div_assoc]

theorem pencil_eqn {Z : Five.YType} (u : ℝ × Plane) (h : Y (a,u.1) = Z u.1) :
    Eqn a (P3.loc a) Z (pt u) (pencil Y ((a,u.1),u.2)) := by
  intro v j
  let w : Params := ((a,u.1),u.2)
  have hv : velocity Y w = Five.velN Z (ep (embed (pt u))) := by
    simp only [velocity,speed,E,w,h,Five.velN,Five.C,ep,embed,pt]
  have he : surface Y w = Five.eta Z (ep (embed (pt u))) := by
    simp only [surface,E,w,h,Five.eta,ep,embed,pt]
  have ht : flux Y w = Five.tau Z (ep (embed (pt u))) / (Real.tanh a:ℂ) := by
    simp only [flux,speed,E,w,h,Five.tau,Five.C,ep,embed,pt]
  have hf : freq w = AllOp.freq a (P3.loc a) (embed (pt u)) := rfl
  have hq (b : W) : unpack (D w b) j = Q (P3.loc a) (pt u) j * unpack b j := by
    change unpack ((X w:ℂ) • R b - AllOp.N b) j = _
    rw [un_sub,un_sm,unR,unN]
    unfold Q q
    simp only [X,w,pt,Complex.ofReal_sub,Complex.ofReal_intCast]
    ring
  have hg (b : W) : unpack (G Y w b) j = K a (P3.loc a) Z (pt u) j * unpack b j := by
    change unpack (flux Y w • R (tangent (a,X w) b)) j = _
    rw [un_sm,unR,unpack,tangent_apply,ht,K,unpack]
    change _ = Five.tau Z _ * (Real.tanh (a*(X w - j)):ℂ) / _ / _ * _
    ring
  change unpack (pencil Y w v).1 j = _ ∧ unpack (pencil Y w v).2 j = _
  simp only [pencil,tile_apply,A,B,add_apply,sub_apply,ContinuousLinearMap.comp_apply,
    smul_apply,un_add,un_sub,un_sm,hq,hg,unR,hv,he,hf]
  unfold U Q
  constructor <;> ring
end HPTBW.Depth
