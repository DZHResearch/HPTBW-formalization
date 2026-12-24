import HPTBW.Instability.Quintic.FiveWaveMul
/-! The analytic profile realizes the finite wave recurrence at every order. -/
noncomputable section
open Finset
namespace HPTBW.Five
open Paper

variable {a : ℝ} {Y : YType}

theorem stat_one (ha : 0 < a) : stat a 1 = 1 := by
  have h : symbol a 1 = c₀ a ^ 2 := by simp [symbol,carrier_c₀_sq ha]
  rw [stat,h,div_self (pow_ne_zero 2 (carrier_c₀_pos ha).ne')]

theorem stat_ne (ha : 0 < a) {j : ℤ} (hj : ¬(j=1 ∨ j= -1)) : 1 - stat a j ≠ 0 := by
  have h := carrier_ne ha (not_or.mp hj).1 (not_or.mp hj).2
  unfold stat
  exact_mod_cast h

private theorem off_eq {K : ℝ} {u v b d t : ℂ} (hk : 1-K ≠ 0)
    (h1 : u = v + b) (h2 : v = K*u + K*t + d * (1/2)) :
    u = (b+d/2+K*t)/(1-(K:ℂ)) := by
  apply (eq_div_iff (by exact_mod_cast hk : 1-(K:ℂ) ≠ 0)).mpr
  linear_combination h1 + h2

private theorem speed_eqn {u v b d t : ℂ}
    (h1 : u = v + b) (h2 : v = u + t*(1/2) + d * (1/2)) :
    t = -2*(b+d/2) := by linear_combination -2*h1 - 2*h2

private theorem all_coeffs (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ) :
    (∀ j, unpack (jet n (eta Y) z) j = (etaC a n j:ℂ)) ∧
    (∀ j, unpack (jet n (velN Y) z) j = (velC a n j:ℂ)) ∧
    ∀ k, n = k+1 → jet k (tau Y) z = (tauC a k:ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  cases n with
  | zero => simp [unpack]
  | succ n =>
    have he := fun k hk => (ih k hk).1
    have hv := fun k hk => (ih k hk).2.1
    have ht := fun k hk => (ih (k+1) hk).2.2 k rfl
    have eq (j : ℤ) :
        let h := unpack (jet (n+1) (eta Y) z) j
        let v := unpack (jet (n+1) (velN Y) z) j
        h = v + (evaC a (n+1) j:ℂ) ∧
        v = (stat a j:ℂ)*h +
          (stat a j:ℂ) * ((∑ k ∈ range (n+1-2), tauC a (k+1) * etaC a (n+1-(k+1)) j : ℝ) : ℂ) +
          (if n=0 then 0 else jet n (tau Y) z * ((stat a j:ℂ)*(etaC a 1 j:ℂ))) +
          (vvaC a (n+1) j:ℂ)*(1/2) := by
      have ηa := eta_an hY z
      have va := vel_an hY z
      have eu := wave_product (A:=etaC a) (B:=velC a) ηa va (eta_base Y z) (vel_base Y z)
        he hv (etaC_out a) j
      have vv := wave_product (A:=velC a) (B:=velC a) va va (vel_base Y z) (vel_base Y z)
        hv hv (velC_out a) j
      have sc := wave_scalar (n:=n) a j (fun k => jet k (tau Y) z)
        (fun k => unpack (jet k (eta Y) z) j) (by simp) (by simp [unpack]) ht (fun k hk => he k hk j)
      obtain ⟨h1,h2⟩ := jet_wave_system ha hY (n+1) z j

      rw [eu] at h1
      rw [vv,sc] at h2
      exact ⟨h1,h2⟩
    have hnt (j : ℤ) : unpack (jet (n+1) (eta Y) z) j = (etaC a (n+1) j:ℂ) := by
      by_cases hj : j = 1 ∨ j = -1
      · rw [jet_wave_carrier ha hY _ _ hj,etaC_carrier a _ hj]
        split <;> norm_num
      obtain ⟨h1,h2⟩ := eq j
      simp only [etaC_one, ite_eq_right hj, Complex.ofReal_zero, mul_zero,ite_self,add_zero] at h2
      rw [etaC_off a (n+1) hj]
      simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_one,Complex.ofReal_mul]
      exact off_eq (stat_ne ha hj) h1 h2
    refine ⟨hnt,?_,?_⟩
    · intro j
      rw [velC_eq,Complex.ofReal_sub,← hnt]
      exact (eq_sub_iff_add_eq.mpr (eq j).1.symm)
    · intro k hk
      have hn : k=n := by omega
      subst k
      cases n with
      | zero => simp
      | succ m =>
        obtain ⟨h1,h2⟩ := eq 1
        have hz : (∑ k ∈ range (m+1+1-2), tauC a (k+1) * etaC a (m+1+1-(k+1)) 1) = 0 := by
          apply sum_eq_zero
          intro i hi
          have := mem_range.mp hi
          rw [etaC_carrier a _ (.inl rfl),ite_eq_right (by omega),mul_zero]
        rw [hz,stat_one ha,etaC_one] at h2
        simp only [Complex.ofReal_zero,Complex.ofReal_one,one_mul,add_zero,Nat.succ_ne_zero,
          ite_false,ite_true, Complex.ofReal_div, Complex.ofReal_ofNat, true_or] at h2
        rw [tauC_succ]
        push_cast
        exact speed_eqn h1 h2

theorem jet_eta (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ) (j : ℤ) :
    unpack (jet n (eta Y) z) j = (etaC a n j:ℂ) :=
  (all_coeffs ha hY n z).1 j

theorem jet_vel (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ) (j : ℤ) :
    unpack (jet n (velN Y) z) j = (velC a n j:ℂ) :=
  (all_coeffs ha hY n z).2.1 j

theorem jet_tau (ha : 0 < a) (hY : Germ a Y) (n : ℕ) (z : ℂ) :
    jet n (tau Y) z = (tauC a n:ℂ) :=
  (all_coeffs ha hY (n+1) z).2.2 n rfl

end HPTBW.Five
