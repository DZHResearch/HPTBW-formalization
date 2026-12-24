import HPTBW.Instability.SixthOrder.SixRows
import HPTBW.Instability.Quintic.FiveWave
import HPTBW.Instability.SixthOrder.SixJetSymbols

/-! Extract the two Fourier equations from the analytic columns. Only the wave
factor of a convolution needs a support bound. The other factor remains an
arbitrary Banach-space valued analytic germ. -/
noncomputable section
open Filter Topology Finset
namespace HPTBW.Six
open HPTBW.Five
open Paper

variable {a : ℝ} {Y : YType} {c : Center} {k : ℤ} {z : ℂ}
  {f g : Two → W} {u : Two → ℂ}

private def modes (f : Two → W) (z : ℂ) : Seq := fun n j => unpack (jet n f z) j

private theorem jet_cv (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z))
    (w : ℕ → ℤ → ℝ) (hw : ∀ m i, unpack (jet m f z) i = (w m i:ℂ))
    (h0 : ∀ i, w 0 i = 0) (hs : ∀ {m : ℕ} {i : ℤ}, (m:ℤ) < |i| → w m i = 0)
    (n : ℕ) (j : ℤ) :
    jet n (fun p => unpack (wc (f p) (g p)) j) z = cv w (modes g z) j n := by
  have support (m : ℕ) (_ : m ≤ n) (i : ℤ) (hi : (m:ℤ) < |i|) :
      unpack (jet m f z) i = 0 := by rw [hw,hs hi,Complex.ofReal_zero]
  rw [jet_unpack n j (wave_wc_an hf hg),unpack_jet_wc n j hf hg support,sum_range_succ']
  simp [hw,h0,cv,modes,-jet_zero]

private theorem jet_dl (hu : AnalyticAt ℂ u (0,z)) (hf : AnalyticAt ℂ f (0,z))
    (s : ℕ → ℂ) (hc : ∀ m ≤ 6, jet m u z = s m) (n : ℕ) (hn : n ≤ 6) (j : ℤ) :
    jet n (fun p => u p * unpack (f p) j) z =
      s 0 * modes f z n j + dl s (modes f z) j n := by
  rw [jet_mul n hu (unpack_an j hf),sum_range_succ',add_comm,hc 0 (by decide),Nat.sub_zero,
    jet_unpack n j hf]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.mp hm
  rw [hc (m+1) (by omega),jet_unpack _ j hf]
  rfl

private theorem jet_b (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (c : Center)
    (hf : AnalyticAt ℂ f (0,z)) (n : ℕ) (hn : n ≤ 6) (j : ℤ) :
    jet n (fun p => (1-uSym a c j p) * unpack (f p) j) z =
      (1-(u0 a j:ℂ)) * modes f z n j - dl (uj a c j z) (modes f z) j n := by
  have hu := uSym_an ha hx c j z
  have h : AnalyticAt ℂ (fun p => uSym a c j p * unpack (f p) j) (0,z) :=
    hu.mul (unpack_an j hf)
  simp only [sub_mul,one_mul]
  rw [jet_sub n (unpack_an j hf) h,jet_unpack n j hf,
    jet_dl hu hf (uj a c j z) (jet_uSym ha hx c j z) n hn j]
  change modes f z n j - ((u0 a j:ℂ)*modes f z n j + _) = _
  ring

private theorem jet_mass (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hY : Germ a Y) (c : Center)
    (j : ℤ) (z : ℂ) (n : ℕ) (hn : n ≤ 6) :
    jet n (fun p => tau Y p * kSym a c j p) z =
      (mass a c (fun l => kk a (q0 a l)) j n:ℂ) := by
  rw [jet_mul n (tau_an hY z) (kSym_an ha hx c j z),mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro m _
  rw [Complex.ofReal_mul,jet_tau ha hY,jet_kSym ha hx c j z _ (by omega)]

private theorem jet_Kh (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hY : Germ a Y) (c : Center)
    (hf : AnalyticAt ℂ f (0,z)) (n : ℕ) (hn : n ≤ 6) (j : ℤ) :
    jet n (fun p => tau Y p * kSym a c j p * unpack (f p) j) z =
      (scaledK a (q0 a j):ℂ) * modes f z n j +
        dl (fun l => (mass a c (fun i => kk a (q0 a i)) j l:ℂ)) (modes f z) j n := by
  have h : AnalyticAt ℂ (fun p => tau Y p * kSym a c j p) (0,z) :=
    (tau_an hY z).mul (kSym_an ha hx c j z)
  rw [jet_dl h hf _ (jet_mass ha hx hY c j z) n hn j]
  congr 2
  simp [mass,kj]

private theorem col_equations (v : Col a Y c k) (z : ℂ) (j : ℤ) :
    ∀ᶠ e : ℝ in 𝓝 0,
      let p : Two := (e,z)
      (unpack (v.r p) j + unpack (wc (eta Y p) (v.r p)) j =
        (1-uSym a c j p) * unpack (v.h p) j - unpack (wc (velN Y p) (v.h p)) j) ∧
      (unpack (v.R p) j = tau Y p * kSym a c j p * unpack (v.h p) j -
        (1-uSym a c j p) * unpack (v.r p) j + unpack (wc (velN Y p) (v.r p)) j) ∧
      (if j = -1 ∨ j = -5 then unpack (v.h p) j = if j = k then 1 else 0
        else unpack (v.R p) j = 0) := by
  have ht : Tendsto (fun e : ℝ => (e,z)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (v.eqn z)] with e he
  dsimp only
  rw [uSym_real,kSym_real]
  exact he j

theorem rows_of (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hY : Germ a Y)
    (v : Col a Y c k) (z : ℂ) :
    ∃ w : Rows a c (fun j => kk a (q0 a j)) k z, ∀ n j, w.L n j = jet n (entry v j) z := by
  have he := eta_an hY z
  have hv := vel_an hY z
  have hh := v.ah z
  have hr := v.ar z
  have hR := v.aR z
  have hb (j : ℤ) : AnalyticAt ℂ (fun p => 1 - uSym a c j p) (0,z) :=
    analyticAt_const.sub (uSym_an ha hx c j z)
  have je := jet_cv he hr (etaC a) (fun m => jet_eta ha hY m z) (etaC_zero a) (etaC_out a)
  have jv := jet_cv hv hh (velC a) (fun m => jet_vel ha hY m z) (velC_zero a) (velC_out a)
  have jr := jet_cv hv hr (velC a) (fun m => jet_vel ha hY m z) (velC_zero a) (velC_out a)
  refine ⟨⟨modes v.h z,modes v.r z,modes v.R z,?_,?_,?_⟩,?_⟩
  · intro n hn j
    have h1 := unpack_an j hr
    have h2 := unpack_an j (wave_wc_an he hr)
    have h3 : AnalyticAt ℂ (fun p => (1-uSym a c j p) * unpack (v.h p) j) (0,z) :=
      (hb j).mul (unpack_an j hh)
    have h4 := unpack_an j (wave_wc_an hv hh)
    have h := jet_congr_real n (h1.add h2) (h3.sub h4) ((col_equations v z j).mono fun _ e => e.1)
    have eq := (jet_add n h1 h2).symm.trans (h.trans (jet_sub n h3 h4))
    rw [jet_unpack n j hr,je,jv,jet_b ha hx c hh n hn j] at eq
    exact eq_sub_iff_add_eq.mpr eq
  · intro n hn j
    have h1 := unpack_an j hR
    have h2 : AnalyticAt ℂ (fun p => tau Y p * kSym a c j p * unpack (v.h p) j) (0,z) :=
      ((tau_an hY z).mul (kSym_an ha hx c j z)).mul (unpack_an j hh)
    have h3 : AnalyticAt ℂ (fun p => (1-uSym a c j p) * unpack (v.r p) j) (0,z) :=
      (hb j).mul (unpack_an j hr)
    have h4 := unpack_an j (wave_wc_an hv hr)
    have h := jet_congr_real n h1 ((h2.sub h3).add h4)
      ((col_equations v z j).mono fun _ e => e.2.1)
    have eq := h.trans ((jet_add n (h2.sub h3) h4).trans
      (congrArg₂ (· + ·) (jet_sub n h2 h3) (jr n j)))
    rw [jet_unpack n j hR,jet_Kh ha hx hY c hh n hn j,jet_b ha hx c hr n hn j] at eq
    exact eq.trans (by ring)
  · intro n hn j
    have h := (col_equations v z j).mono fun _ e => e.2.2
    split
    · next hj =>
      simp only [ite_eq_left hj] at h
      have heq := jet_congr_real n (unpack_an j hh) (analyticAt_const
        (v := if j = k then (1:ℂ) else 0)) h
      rw [jet_unpack n j hh,jet_const] at heq
      exact heq.trans (by simp [ite_and])
    · next hj =>
      simp only [ite_eq_right hj] at h
      have heq := jet_congr_real n (unpack_an j hR) (analyticAt_const (v := (0:ℂ))) h
      rw [jet_unpack n j hR,jet_const,ite_self] at heq
      exact heq
  · intro n j
    exact (jet_unpack n j hR).symm

end HPTBW.Six
