import HPTBW.HigherOrder.Coupling.LeadingLink
import HPTBW.HigherOrder.Operator.AllOpBase
import HPTBW.Instability.SixthOrder.SixJetSymBase

/-!
# Analytic coefficient families for the leading jets

See `u_an` and `k_an`.
-/

noncomputable section
namespace HPTBW.General.Leading
open Five Paper Filter Topology Finset
set_option maxHeartbeats 800000

def modes (f : Two → W) : Modes := fun n j => unpack (jet n f 0) (-j)

theorem convolution {f g : Two → W} (hf : AnalyticAt ℂ f (0,0)) (hg : AnalyticAt ℂ g (0,0))
    (w : ℕ → ℤ → ℝ) (hw : ∀ n j, unpack (jet n f 0) j = (w n j:ℂ))
    (hz : ∀ j, w 0 j = 0) (hs : ∀ {n : ℕ} {j : ℤ}, (n:ℤ) < |j| → w n j = 0)
    (he : ∀ n j, w n (-j) = w n j) (n i : ℕ) :
    jet n (fun t => unpack (wc (f t) (g t)) (-(i:ℤ))) 0 = convol w (modes g) n i := by
  have support (m : ℕ) (_ : m ≤ n) (j : ℤ) (h : (m:ℤ) < |j|) :
      unpack (jet m f 0) j = 0 := by rw [hw,hs h,Complex.ofReal_zero]
  rw [jet_unpack n _ (wave_wc_an hf hg),unpack_jet_wc n _ hf hg support,
    ← sum_range_reflect,sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,hw,hz,Complex.ofReal_zero,zero_mul,sum_const_zero,
    add_zero]
  apply sum_congr rfl
  intro k hk
  have hh := mem_range.mp hk
  apply sum_bij (fun j _ => -j)
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · intro j _ l _ e
    exact neg_injective e
  · intro j hj
    refine ⟨-j,?_,neg_neg _⟩
    simp only [mem_Icc] at hj ⊢
    omega
  · intro j _
    rw [he,show n-(n-k) = k by omega]
    simp only [modes,neg_sub]
    ring_nf

theorem multiplier_jet {g : Two → W} (hg : AnalyticAt ℂ g (0,0))
    {f : ℕ → Two → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) (0,0)) (n i : ℕ) :
    jet n (fun t => f i t * unpack (g t) (-(i:ℤ))) 0 =
      f i (0,0) * modes g n i +
        diagonal (fun k j => jet k (f j) 0) (modes g) n i := by
  rw [jet_mul n (hf i) (unpack_an _ hg),← sum_range_reflect,sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,jet_zero,Nat.sub_zero,jet_unpack _ _ hg]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show n-(n-k) = k by omega]
  rfl

/-- The amplitude coordinate is the actual first cosine coefficient.
The second coordinate of Two is a dummy for univariate Taylor extraction. -/
structure Path where
  X : Two → ℂ
  Z : Two → ℂ
  aX : AnalyticAt ℂ X (0,0)
  aZ : AnalyticAt ℂ Z (0,0)
  x0 : X (0,0) = 0
  z0 : Z (0,0) = 0
  realX : ∀ᶠ e : ℝ in 𝓝 0, X (e,0) = ((X (e,0)).re:ℂ)

namespace Path
variable (c : Path)
def atPt (t : Two) : AllOp.Point := (t.1,c.X t,c.Z t)
def atReal (e : ℝ) : AllOp.RealPt := (e,(c.X (e,0)).re,c.Z (e,0))
def qi (x : ℝ) (i : ℕ) (t : Two) := ((x+i:ℝ):ℂ) + c.X t
def U (a x : ℝ) (i : ℕ) (t : Two) := AllOp.freq a x (c.atPt t) / c.qi x i t
def K (a x : ℝ) (Y : YType) (i : ℕ) (t : Two) :=
  tau Y t * Six.shiftedK a (x+i) (c.X t)

theorem at_zero : c.atPt (0,0) = 0 := by simp [atPt,c.x0,c.z0]
theorem an : AnalyticAt ℂ c.atPt (0,0) :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod (c.aX.prod c.aZ)
theorem limit : Tendsto c.atReal (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun e : ℝ => ((e:ℂ),(0:ℂ))) (𝓝 0) (𝓝 ((0,0):Two)) :=
    (by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0)).prodMk_nhds tendsto_const_nhds
  have h := (tendsto_id (x:=𝓝 (0:ℝ))).prodMk_nhds
    ((Complex.continuous_re.continuousAt.tendsto.comp (c.aX.continuousAt.tendsto.comp ht)).prodMk_nhds
      (c.aZ.continuousAt.tendsto.comp ht))
  rw [c.x0,c.z0,Complex.zero_re] at h
  exact h

theorem qi_an (x : ℝ) (i : ℕ) : AnalyticAt ℂ (c.qi x i) (0,0) :=
  analyticAt_const.add c.aX

theorem qi_ne {x : ℝ} (hx : 0 < x) (i : ℕ) : c.qi x i (0,0) ≠ 0 := by
  rw [qi,c.x0,add_zero]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem u_an (a : ℝ) {x : ℝ} (hx : 0 < x) (i : ℕ) : AnalyticAt ℂ (c.U a x i) (0,0) :=
  (analyticAt_const.add c.aZ).div (c.qi_an _ i) (c.qi_ne hx i)
theorem k_an {a x : ℝ} {Y : YType} (ha : 0 < a) (hx : 0 < x) (hY : Germ a Y) (i : ℕ) :
    AnalyticAt ℂ (c.K a x Y i) (0,0) :=
  (tau_an hY 0).mul ((show AnalyticAt ℂ (Six.shiftedK a (x+i)) (c.X (0,0)) by
    rw [c.x0]; exact Six.shiftedK_an ha (by positivity)).comp c.aX)

end Path
end HPTBW.General.Leading
