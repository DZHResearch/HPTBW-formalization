import HPTBW.Depth.DepthReality
import HPTBW.Depth.NeutralRoots

/-! The true frequency shift is complex. The resolvent identity gives
a jointly real analytic divided difference, even at zero shift. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology Paper AllOp
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

def Z : WOp2 := tile AllOp.R 0 0
def Zb : WOp2 :=
  Z - (ContinuousLinearMap.inr ℂ W W).comp
    ((picks 3).comp ((ContinuousLinearMap.snd ℂ W W).comp Z))

theorem border_add (T : WOp2) (z : ℂ) :
    border 3 (T + z • Z) = border 3 T + z • Zb := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [border,Zb,add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    map_sub,map_add,map_smul,smul_sub]
  abel

def columnAt (T : WOp2) (k : ℤ) :=
  Ring.inverse (border 3 T) (0,lp.single 1 k (wt k:ℂ))

theorem basisAt {T : WOp2} (hi : IsUnit (border 3 T)) (k : ℤ) (hk : k = 0 ∨ k = -3) :
    Basis 3 k T (columnAt T k) := by
  apply basis hk
  let b : W × W := (0,lp.single 1 k (wt k:ℂ))
  change (border 3 T * Ring.inverse (border 3 T)) b = b
  rw [Ring.mul_inverse_cancel _ hi]
  rfl

def diff (T : WOp2) (z : ℂ) (k : ℤ) : W × W :=
  Z (columnAt T k) - (T + z • Z)
    (Ring.inverse (border 3 (T + z • Z)) (Zb (columnAt T k)))

theorem resolvent {T : WOp2} {z : ℂ} (k : ℤ)
    (hT : IsUnit (border 3 T)) (hz : IsUnit (border 3 (T + z • Z))) :
    (T + z • Z) (columnAt (T + z • Z) k) =
    T (columnAt T k) + z • diff T z k := by
  let M := border 3 (T + z • Z)
  let b : W × W := (0,lp.single 1 k (wt k:ℂ))
  have h : M (columnAt T k) = b + z • Zb (columnAt T k) := by
    unfold M
    rw [border_add,add_apply,smul_apply]
    congr 1
    change (border 3 T * Ring.inverse (border 3 T)) b = b
    rw [Ring.mul_inverse_cancel _ hT]
    rfl
  have he := congrArg (fun v : W × W => Ring.inverse M v) h
  change (Ring.inverse M * M) (columnAt T k) = Ring.inverse M (b + z • Zb (columnAt T k)) at he
  rw [Ring.inverse_mul_cancel _ hz,map_add,map_smul] at he
  change columnAt T k = columnAt (T + z • Z) k + z • Ring.inverse M (Zb (columnAt T k)) at he
  rw [eq_sub_of_add_eq he.symm,map_sub,map_smul]
  change T (columnAt T k) + z • Z (columnAt T k) - _ = _
  unfold diff
  dsimp only [M]
  rw [smul_sub,add_sub_assoc]

variable {a : ℝ} {Y : Plane → Data.Jet W}
def rowFactor (j : ℤ) (w : Params) := ((X w - j:ℝ):ℂ) / (weight j:ℂ)
def element (Y : Plane → Data.Jet W) (k j : ℤ) (w : Params) (z : ℂ) : ℂ :=
  let T := pencil Y w + z • Z
  unpack (T (columnAt T k)).2 j / rowFactor j w

def move (w : Params) (x t : ℝ) : Params := (w.1,w.2.1+x,w.2.2+t)

theorem real_shift (Y : Plane → Data.Jet W) (w : Params) (x : ℝ) :
    pencil Y w + (x:ℂ) • Z = pencil Y (move w x 0) := by
  have h : A Y (move w x 0) = A Y w + (x:ℂ) • AllOp.R := by
    have hf : freq (move w x 0) = freq w + x := by simp [freq,move,add_assoc]
    have hd : D (move w x 0) = D w := by simp [D,X,move]
    unfold A
    rw [hf,hd,show velocity Y (move w x 0) = velocity Y w from rfl]
    apply ContinuousLinearMap.ext
    intro f
    simp only [add_apply,sub_apply,smul_apply,add_smul]
    abel
  have hB : B Y (move w x 0) = B Y w := by simp [B,D,X,move,surface,E]
  have hG : G Y (move w x 0) = G Y w := by simp [G,X,move,flux,speed,E]
  unfold pencil Z
  rw [h,hB,hG]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,tile_apply,zero_apply,add_zero,zero_add,Prod.smul_mk,
    Prod.mk_add_mk]
  congr 1 <;> abel

theorem element_real (Y : Plane → Data.Jet W) (k j : ℤ) (w : Params) (x : ℝ) :
    element Y k j w x = complexEntry Y k j (move w x 0) := by
  simp only [element,real_shift,columnAt,complexEntry,raw,col,rowFactor,X,move,add_zero]

theorem units (ha : 0 < a) (hy : WaveFamily a Y) {w : Plane → Params}
    (hw : AnalyticAt ℝ w 0) (hw0 : w 0 = ((a,0),0)) :
    AnalyticAt ℝ (fun u : V => border 3 (pencil Y (w u.1) + u.2 • Z)) 0 ∧
    ∀ᶠ u in 𝓝 (0:V), IsUnit (border 3 (pencil Y (w u.1) + u.2 • Z)) := by
  have ht : AnalyticAt ℝ (fun u : V => border 3 (pencil Y (w u.1) + u.2 • Z)) 0 := by
    simp only [border_add]
    have aw : AnalyticAt ℝ (fun u : V => w u.1) 0 := hw.comp (f:=Prod.fst) analyticAt_fst
    have ab : AnalyticAt ℝ (fun u : V => border 3 (pencil Y (w u.1))) 0 :=
      (Depth.border_an (pencil_an ha hy) 3).comp_of_eq aw hw0
    exact ab.add (analyticAt_snd.smul analyticAt_const)
  refine ⟨ht,ht.continuousAt.eventually (Units.isOpen.eventually_mem ?_)⟩
  simpa [hw0] using pencil_unit ha hy

theorem divided (ha : 0 < a) (hy : WaveFamily a Y) {w : Plane → Params}
    (hw : AnalyticAt ℝ w 0) (hw0 : w 0 = ((a,0),0)) (k j : ℤ) (hj : j = 0 ∨ j = -3) :
    ∃ L : V → ℂ, AnalyticAt ℝ L 0 ∧ ∀ᶠ u in 𝓝 (0:V),
      element Y k j (w u.1) u.2 = complexEntry Y k j (w u.1) + u.2 * L u := by
  let T := fun u : V => pencil Y (w u.1)
  have aw : AnalyticAt ℝ (fun u : V => w u.1) 0 := hw.comp (f:=Prod.fst) analyticAt_fst
  have at' : AnalyticAt ℝ T 0 := (pencil_an ha hy).comp_of_eq aw hw0
  have hu : IsUnit (border 3 (T 0)) := by simpa [T,hw0] using pencil_unit ha hy
  have ab : AnalyticAt ℝ (fun u => border 3 (T u)) 0 :=
    (Depth.border_an (pencil_an ha hy) 3).comp_of_eq aw hw0
  have ai : AnalyticAt ℝ (fun u => Ring.inverse (border 3 (T u))) 0 := (analyticAt_inverse (𝕜:=ℝ) hu.unit).comp (f:=fun u => border 3 (T u)) ab
  let b : W × W := (0,lp.single 1 k (wt k:ℂ))
  have ac : AnalyticAt ℝ (fun u => columnAt (T u) k) 0 :=
    ((ContinuousLinearMap.apply ℂ (W × W) b).analyticAt _).restrictScalars.comp ai
  obtain ⟨am,hm⟩ := units ha hy hw hw0
  have im := (analyticAt_inverse (𝕜:=ℝ) hm.self_of_nhds.unit).comp
    (f:=fun u : V => border 3 (T u + u.2 • Z)) am
  have app {F : V → WOp2} {v : V → W × W} (hF : AnalyticAt ℝ F 0) (hv : AnalyticAt ℝ v 0) :
      AnalyticAt ℝ (fun u => F u (v u)) 0 :=
    ((ContinuousLinearMap.id ℂ WOp2).analyticAt_bilinear _).restrictScalars.comp₂ hF hv
  have ad : AnalyticAt ℝ (fun u : V => diff (T u) u.2 k) 0 :=
    ((Z.analyticAt _).restrictScalars.comp ac).sub
      (app (at'.add (analyticAt_snd.smul analyticAt_const))
        (app im ((Zb.analyticAt _).restrictScalars.comp ac)))
  let L := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j
  have ar : AnalyticAt ℝ (fun u : V => unpack (diff (T u) u.2 k).2 j) 0 :=
    ((L.analyticAt _).restrictScalars.comp (analyticAt_snd.comp ad)).div_const
  have aq : AnalyticAt ℝ (fun u : V => rowFactor j (w u.1)) 0 :=
    ((Complex.ofRealCLM.analyticAt _).comp (((X_an ha).comp_of_eq aw hw0).sub analyticAt_const)).div_const
  have hq : rowFactor j (w 0) ≠ 0 := by
    rw [hw0]
    apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (weight_pos j).ne')
    apply Complex.ofReal_ne_zero.mpr
    rcases hj with rfl|rfl <;> simp [X] <;> linarith [(P3.loc_spec ha).1.1]
  refine ⟨_,ar.div aq hq,?_⟩
  filter_upwards [ab.continuousAt.eventually (Units.isOpen.eventually_mem hu),hm] with u h₁ h₂
  change unpack ((T u + u.2 • Z) (columnAt (T u + u.2 • Z) k)).2 j / rowFactor j (w u.1) =
    unpack (T u (columnAt (T u) k)).2 j / rowFactor j (w u.1) + _
  rw [resolvent k h₁ h₂,Prod.snd_add,Prod.smul_snd,un_add,un_sm,add_div,mul_div_assoc]
  rfl

end HPTBW.Depth.Neutral
