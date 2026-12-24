import HPTBW.Instability.Quintic.FiveWaveAn
import HPTBW.Instability.Quintic.FiveJet
/-! Coefficient extraction before making any support assumption about products. -/
noncomputable section
open Finset Filter Topology
namespace HPTBW.Five
open Paper

private def modeRead (j : ℤ) : W →L[ℂ] ℂ :=
  (wt j : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j

private theorem modeRead_eq (j : ℤ) (f : W) : modeRead j f = unpack f j := by
  change (wt j : ℂ)⁻¹*f j = f j / (wt j:ℂ)
  rw [div_eq_mul_inv,mul_comm]

variable {f g : Two → W} {z : ℂ}

theorem unpack_an (j : ℤ) (hf : AnalyticAt ℂ f (0,z)) :
    AnalyticAt ℂ (fun p => unpack (f p) j) (0,z) := by
  simp only [← modeRead_eq]
  exact ((modeRead j).analyticAt _).comp hf

theorem jet_unpack (n : ℕ) (j : ℤ) (hf : AnalyticAt ℂ f (0,z)) :
    jet n (fun p => unpack (f p) j) z = unpack (jet n f z) j := by
  simp only [← modeRead_eq]
  exact jet_clm (modeRead j) n hf

theorem unpack_sum_wave {ι : Type*} (s : Finset ι) (u : ι → W) (j : ℤ) :
    unpack (∑ i ∈ s, u i) j = ∑ i ∈ s, unpack (u i) j := by
  simp only [← modeRead_eq,map_sum]

theorem unpack_range_wc (k : ℕ) (j : ℤ) (A B : W)
    (h : ∀ i : ℤ, (k:ℤ) < |i| → unpack A i = 0) :
    unpack (wc A B) j = ∑ i ∈ Icc (-(k:ℤ)) k, unpack A i * unpack B (j-i) := by
  rw [wc_comm,unpack_wc]
  rw [tsum_eq_sum (s:=Icc (-(k:ℤ)) (k:ℤ))]
  · exact sum_congr rfl (fun i _ => mul_comm _ _)
  intro i hi
  rw [h i (by simpa only [← not_le,abs_le,mem_Icc] using hi),mul_zero]

theorem unpack_jet_wc (n : ℕ) (j : ℤ) (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z))
    (hs : ∀ k : ℕ, k ≤ n → ∀ i : ℤ, (k:ℤ) < |i| → unpack (jet k f z) i = 0) :
    unpack (jet n (fun p => wc (f p) (g p)) z) j =
      ∑ k ∈ range (n+1), ∑ i ∈ Icc (-(k:ℤ)) k,
        unpack (jet k f z) i * unpack (jet (n-k) g z) (j-i) := by
  rw [jet_bilin wc n hf hg,unpack_sum_wave]
  exact sum_congr rfl (fun k hk => unpack_range_wc k j _ _ (hs k (Nat.le_of_lt_succ (mem_range.mp hk))))

theorem wave_wc_an (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    AnalyticAt ℂ (fun p => wc (f p) (g p)) (0,z) :=
  (wc.analyticAt_bilinear _).comp₂ hf hg

theorem jet_scale (k : ℂ) (n : ℕ) {u : Two → ℂ} (hu : AnalyticAt ℂ u (0,z)) :
    jet n (fun p => k*u p) z = k*jet n u z := by
  exact jet_clm (k • ContinuousLinearMap.id ℂ ℂ) n hu

theorem jet_scale' (k : ℂ) (n : ℕ) {u : Two → ℂ} (hu : AnalyticAt ℂ u (0,z)) :
    jet n (fun p => u p*k) z = jet n u z*k := by
  simp only [mul_comm _ k,jet_scale k n hu]

variable {a : ℝ} {Y : YType}

theorem jet_wave_carrier (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ)
    {j : ℤ} (hj : j=1 ∨ j= -1) :
    unpack (jet n (eta Y) z) j = if n=1 then 1/2 else 0 := by
  have hp : AnalyticAt ℂ (fun p : Two => p.1) (0,z) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have h := jet_congr_real n (unpack_an j (eta_an hY z)) (hp.mul analyticAt_const) (wave_carrier ha hY z hj)
  have h' := h.trans (jet_scale' (1/2) n hp)
  rw [jet_unpack n j (eta_an hY z)] at h'
  change _ = jet n Prod.fst z * (1/2) at h'
  rw [jet_fst] at h'
  split <;> rename_i hn <;> simpa [hn] using h'

theorem jet_wave_system (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ) (j : ℤ) :
    let H := eta Y
    let V := velN Y
    unpack (jet n H z) j = unpack (jet n V z) j +
      unpack (jet n (fun p => wc (H p) (V p)) z) j ∧
    unpack (jet n V z) j =
      (∑ k ∈ range (n+1), jet k (tau Y) z * ((stat a j:ℂ)*unpack (jet (n-k) H z) j)) +
      unpack (jet n (fun p => wc (V p) (V p)) z) j * (1/2) := by
  have h := wave_system ha hY z j
  have hη := eta_an hY z
  have hv := vel_an hY z
  have ht := tau_an hY z
  have huu := unpack_an j (wave_wc_an hv hv)
  have hev := unpack_an j (wave_wc_an hη hv)
  have hs := unpack_an j hη
  have hr := unpack_an j hv
  have h1 := jet_congr_real n hs (hr.add hev) (h.mono fun _ e => e.1)
  have hk : AnalyticAt ℂ (fun p => (stat a j:ℂ)*unpack (eta Y p) j) ((0,z):Two) :=
    analyticAt_const.mul hs
  have hc : AnalyticAt ℂ (fun p => unpack (wc (velN Y p) (velN Y p)) j * (1/2)) ((0,z):Two) :=
    huu.mul analyticAt_const
  have h2 := jet_congr_real n hr ((ht.mul hk).add hc) (h.mono fun _ e => e.2)
  have hf := h1.trans (jet_add n hr hev)
  rw [jet_unpack n j hη, jet_unpack n j hv, jet_unpack n j (wave_wc_an hη hv)] at hf
  have hu := h2.trans ((jet_add n (ht.mul hk) hc).trans
    (congrArg₂ (· + ·) (jet_mul n ht hk) (jet_scale' (1/2) n huu)))
  rw [jet_unpack n j hv,jet_unpack n j (wave_wc_an hv hv)] at hu
  simp only [jet_scale _ _ hs, jet_unpack _ j hη] at hu
  exact ⟨hf,hu⟩

end HPTBW.Five
