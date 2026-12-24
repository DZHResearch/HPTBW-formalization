import HPTBW.Instability.Quintic.FiveWaveSupp
import HPTBW.Instability.Quintic.FiveWaveJet

/-! The two nonlinear coefficient sums can be formed using only the lower rows.
At order n ≥ 2 the last unknown τ_(n−1) is multiplied by η_1. -/
noncomputable section
open Finset
namespace HPTBW.Five

theorem wave_product {n : ℕ} {f g : Two → W} {z : ℂ} {A B : ℕ → ℤ → ℝ}
    (hf : AnalyticAt ℂ f (0,z)) (hg : AnalyticAt ℂ g (0,z))
    (hf0 : f (0,z) = 0) (hg0 : g (0,z) = 0)
    (ha : ∀ k < n, ∀ j, unpack (jet k f z) j = (A k j:ℂ))
    (hb : ∀ k < n, ∀ j, unpack (jet k g z) j = (B k j:ℂ))
    (hA : ∀ {k : ℕ} {j : ℤ}, (k:ℤ) < |j| → A k j = 0) (j : ℤ) :
    unpack (jet n (fun p => wc (f p) (g p)) z) j = (waveMul A B n j:ℂ) := by
  cases n with
  | zero => simp [hf0,waveMul,unpack]
  | succ n =>
    rw [jet_bilin wc _ hf hg, unpack_sum_wave, sum_range_succ, sum_range_succ']
    simp only [Nat.sub_self,Nat.sub_zero,jet_zero,hf0,hg0,map_zero,zero_apply]
    have u0 : unpack 0 j = 0 := by simp [unpack]
    simp only [u0,add_zero,waveMul,Nat.add_sub_cancel,Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl ?_
    intro k hk
    have hx := mem_range.mp hk
    have hA' (i : ℤ) (hi : ((k+1:ℕ):ℤ) < |i|) : unpack (jet (k+1) f z) i = 0 := by
      rw [ha _ (by omega),hA hi,Complex.ofReal_zero]
    rw [unpack_range_wc _ _ _ _ hA']
    push_cast
    refine sum_congr rfl ?_
    intro i _
    rw [ha _ (by omega),hb _ (by omega)]

/-- Isolate the unknown speed correction in the scalar product. -/
theorem wave_scalar {n : ℕ} (a : ℝ) (j : ℤ) (T H : ℕ → ℂ)
    (ht : T 0 = 1) (hh : H 0 = 0)
    (hti : ∀ k, k+1 < n+1 → T k = (tauC a k:ℂ))
    (hhi : ∀ k < n+1, H k = (etaC a k j:ℂ)) :
    ∑ k ∈ range (n+1+1), T k * ((stat a j:ℂ) * H (n+1-k)) =
    (stat a j:ℂ)*H (n+1) +
      (stat a j:ℂ) * ((∑ k ∈ range (n+1-2), tauC a (k+1) * etaC a (n+1-(k+1)) j : ℝ) : ℂ) +
      (if n=0 then 0 else T n * ((stat a j:ℂ) * (etaC a 1 j:ℂ))) := by
  rw [sum_range_succ,sum_range_succ',ht]
  simp only [Nat.sub_self,Nat.sub_zero,hh,mul_zero,one_mul,add_zero]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ]
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
      Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    have h1 : H 1 = (etaC a 1 j:ℂ) := hhi _ (by omega)
    have hs : (∑ k ∈ range m, T (k+1) * ((stat a j:ℂ) * H (m+1-k))) =
        ∑ k ∈ range m, (stat a j:ℂ) * ((tauC a (k+1):ℂ)*(etaC a (m+1-k) j:ℂ)) := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [hti _ (by omega),hhi _ (by omega)]
      ring
    rw [hs,show m+1-m=1 by omega,h1]
    ring

end HPTBW.Five
