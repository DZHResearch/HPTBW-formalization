import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring

/-!
# Products and restriction of Taylor jets (p = 3)

See `jet_mul` and `jet_congr_real`.
-/

noncomputable section
open Filter Topology Function
namespace HPTBW.Five

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

def tail (n : ℕ) (f : ℂ × ℂ → E) (p : ℂ × ℂ) : E :=
  (swap dslope (0:ℂ))^[n] (fun e : ℂ => f (e,p.2)) p.1

def jet (n : ℕ) (f : ℂ × ℂ → E) (z : ℂ) : E := tail n f (0,z)

@[simp] theorem jet_zero (f : ℂ × ℂ → E) (z : ℂ) : jet 0 f z = f (0,z) := rfl
theorem tail_zero (n : ℕ) (f : ℂ × ℂ → E) (z : ℂ) : tail n f (0,z) = jet n f z := rfl

theorem jet_factor {n : ℕ} {f : ℂ × ℂ → E} (h : ∀ z, ∀ k < n, jet k f z = 0)
    (p : ℂ × ℂ) : f p = p.1 ^ n • tail n f p := by
  have H := pow_sub_smul_iterate_dslope_of_zero (f := fun e : ℂ => f (e,p.2))
    (a := (0:ℂ)) n (h p.2) p.1
  rw [sub_zero] at H
  exact H.symm

private theorem slice {z : ℂ} {f : ℂ × ℂ → E} (hf : AnalyticAt ℂ f (0,z)) :
    AnalyticAt ℂ (fun e : ℂ => f (e,z)) 0 :=
  hf.comp (f := fun e : ℂ => (e,z)) (analyticAt_id.prod analyticAt_const)

private def coeff (n : ℕ) (f : ℂ → E) := (swap dslope (0:ℂ))^[n] f 0

private theorem cs (n : ℕ) (f : ℂ → E) : coeff (n+1) f = coeff n (dslope f 0) := by
  rw [coeff, iterate_succ_apply]; rfl

private theorem ds_id {f g : ℂ → E} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ e : ℂ, e ≠ 0 → e • g e = f e - f 0) : dslope f 0 = g := by
  have aux (e : ℂ) (he : e ≠ 0) : dslope f 0 e = g e := by
    apply smul_right_injective E he
    simpa [h e he] using sub_smul_dslope f 0 e
  funext e
  by_cases he : e = 0
  · subst e
    exact tendsto_nhds_unique (((hf.dslope 0).continuousAt.continuousWithinAt
      (s := {0}ᶜ)).congr' (eventually_mem_nhdsWithin.mono aux))
      (hg.continuousAt.continuousWithinAt (s := {0}ᶜ))
  · exact aux e he

private theorem cconst (n : ℕ) (v : E) : coeff n (fun _ => v) = if n = 0 then v else 0 := by
  induction n generalizing v with
  | zero => simp [coeff]
  | succ n ih =>
    have h : dslope (fun _ : ℂ => v) 0 = fun _ => 0 :=
      ds_id analyticAt_const analyticAt_const (by simp)
    rw [cs,h,ih]
    simp

theorem jet_const (n : ℕ) (v : E) (z : ℂ) :
    jet n (fun _ => v) z = if n = 0 then v else 0 := cconst n v

theorem jet_snd (n : ℕ) (z : ℂ) : jet n Prod.snd z = if n = 0 then z else 0 := cconst n z

theorem jet_fst (n : ℕ) (z : ℂ) : jet n Prod.fst z = if n = 1 then (1:ℂ) else 0 := by
  change coeff n (fun e : ℂ => e) = _
  cases n with
  | zero => simp [coeff]
  | succ n =>
    have he : dslope (fun e : ℂ => e) 0 = fun _ => 1 :=
      ds_id analyticAt_id analyticAt_const (by simp)
    rw [cs,he,cconst]
    simp

private theorem cadd (n : ℕ) {f g : ℂ → E} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeff n (fun x => f x + g x) = coeff n f + coeff n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : dslope (fun x => f x + g x) 0 = fun x => dslope f 0 x + dslope g 0 x := by
      apply ds_id (hf.add hg) ((hf.dslope 0).add (hg.dslope 0))
      intro e _
      simp only [Pi.add_apply]
      rw [smul_add, show e • dslope f 0 e = f e - f 0 by simpa using sub_smul_dslope f 0 e,
        show e • dslope g 0 e = g e - g 0 by simpa using sub_smul_dslope g 0 e]
      abel
    rw [cs,h,ih (hf.dslope 0) (hg.dslope 0),cs,cs]

private theorem cclm (L : E →L[ℂ] F) (n : ℕ) {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    coeff n (fun x => L (f x)) = L (coeff n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : dslope (fun x => L (f x)) 0 = fun x => L (dslope f 0 x) :=
      funext fun x => L.dslope_comp f _ x (fun _ => hf.differentiableAt)
    rw [cs,h,ih (hf.dslope 0),cs]

private theorem cbilin (L : E →L[ℂ] F →L[ℂ] G) (n : ℕ) {f : ℂ → E} {g : ℂ → F}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeff n (fun x => L (f x) (g x)) = ∑ i ∈ Finset.range (n+1), L (coeff i f) (coeff (n-i) g) := by
  induction n generalizing f with
  | zero => simp [coeff]
  | succ n ih =>
    have h1 : AnalyticAt ℂ (fun x => L (f 0) (dslope g 0 x)) 0 := ((L (f 0)).analyticAt _).comp (hg.dslope 0)
    have h2 : AnalyticAt ℂ (fun x => L (dslope f 0 x) (g x)) 0 := (L.analyticAt_bilinear _).comp₂ (hf.dslope 0) hg
    have h : dslope (fun x => L (f x) (g x)) 0 =
        fun x => L (f 0) (dslope g 0 x) + L (dslope f 0 x) (g x) := by
      apply ds_id ((L.analyticAt_bilinear _).comp₂ hf hg) (h1.add h2)
      intro e _
      have eq (u : ℂ → E) : e • dslope u 0 e = u e - u 0 := by simpa using sub_smul_dslope u 0 e
      have eg : e • dslope g 0 e = g e - g 0 := by simpa using sub_smul_dslope g 0 e
      change e • (L (f 0) (dslope g 0 e) + L (dslope f 0 e) (g e)) = L (f e) (g e) - L (f 0) (g 0)
      rw [smul_add,← map_smul,eg,map_sub,← smul_apply,← map_smul,
        eq,map_sub,sub_apply]
      abel
    rw [cs,h,cadd n h1 h2,cclm (L (f 0)) n (hg.dslope 0),ih (hf.dslope 0)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, cs]
    rw [add_comm]
    rfl

variable {z : ℂ} {f g : ℂ × ℂ → E}

theorem jet_add (n : ℕ) (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    jet n (fun p => f p + g p) z = jet n f z + jet n g z := cadd n (slice hf) (slice hg)

theorem jet_clm (L : E →L[ℂ] F) (n : ℕ) (hf : AnalyticAt ℂ f (0,z)) :
    jet n (fun p => L (f p)) z = L (jet n f z) := cclm L n (slice hf)

theorem jet_neg (n : ℕ) (hf : AnalyticAt ℂ f (0,z)) :
    jet n (fun p => -f p) z = -jet n f z := jet_clm (-ContinuousLinearMap.id ℂ E) n hf

theorem jet_sub (n : ℕ) (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    jet n (fun p => f p - g p) z = jet n f z - jet n g z := by
  simp only [sub_eq_add_neg]
  rw [jet_add n hf (show AnalyticAt ℂ (fun p => -g p) (0,z) from hg.neg),jet_neg n hg]

theorem jet_bilin (L : E →L[ℂ] F →L[ℂ] G) (n : ℕ) {g : ℂ × ℂ → F}
    (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    jet n (fun p => L (f p) (g p)) z = ∑ i ∈ Finset.range (n+1), L (jet i f z) (jet (n-i) g z) :=
  cbilin L n (slice hf) (slice hg)

theorem jet_smul (n : ℕ) {f : ℂ × ℂ → ℂ} {g : ℂ × ℂ → F}
    (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    jet n (fun p => f p • g p) z = ∑ i ∈ Finset.range (n+1), jet i f z • jet (n-i) g z :=
  jet_bilin (ContinuousLinearMap.lsmul ℂ ℂ) n hf hg

theorem jet_mul (n : ℕ) {f g : ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z)) :
    jet n (fun p => f p * g p) z = ∑ i ∈ Finset.range (n+1), jet i f z * jet (n-i) g z :=
  jet_smul n hf hg

private theorem realcongr (n : ℕ) {u v : ℂ → E} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (h : ∀ᶠ e : ℝ in 𝓝[≠] 0, u e = v e) : coeff n u = coeff n v := by
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  induction n generalizing u v with
  | zero =>
    exact tendsto_nhds_unique ((hu.continuousAt.tendsto.comp ht).congr' h)
      (hv.continuousAt.tendsto.comp ht)
  | succ n ih =>
    have e0 : u 0 = v 0 := tendsto_nhds_unique ((hu.continuousAt.tendsto.comp ht).congr' h)
      (hv.continuousAt.tendsto.comp ht)
    rw [cs,cs]
    apply ih (hu.dslope 0) (hv.dslope 0)
    filter_upwards [h,eventually_mem_nhdsWithin] with e he hn
    have en := Complex.ofReal_ne_zero.mpr (show e ≠ 0 from hn)
    rw [dslope_of_ne _ en,dslope_of_ne _ en]
    simp only [slope,he,e0]

theorem jet_congr_real (n : ℕ) (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z))
    (h : ∀ᶠ e : ℝ in 𝓝 0, f (e,z) = g (e,z)) : jet n f z = jet n g z :=
  realcongr n (slice hf) (slice hg) (h.filter_mono nhdsWithin_le_nhds)

end HPTBW.Five
