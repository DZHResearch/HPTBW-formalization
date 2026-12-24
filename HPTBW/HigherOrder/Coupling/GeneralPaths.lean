import HPTBW.HigherOrder.Coupling.GeneralRegular

/-!
# Regularity of the wave and coupling along paths

See `column_regular` and `force_regular`.
-/

noncomputable section
namespace HPTBW.General
open Set Finset

structure Admissible (p : ℕ) (S : Set Params) (u : Params → Inputs) : Prop where
  K : ∀ n ≥ 2, Regular S (fun x => (u x).K n)
  K_ne : ∀ n ≥ 2, ∀ x ∈ S, 1-(u x).K n ≠ 0
  L : ∀ i ≤ p, Regular S (fun x => (u x).L i)
  D : ∀ i, 0 < i → i < p → Regular S (fun x => (u x).D i)
  D_ne : ∀ i, 0 < i → i < p → ∀ x ∈ S, (u x).D i ≠ 0

namespace Admissible
variable {p : ℕ} {S : Set Params} {u : Params → Inputs}

theorem wave_regular (hu : Admissible p S u) (n : ℕ) :
    Regular S (fun x => (waves (u x) n).1) ∧ Regular S (fun x => (waves (u x) n).2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; simp only [waves_zero]; exact ⟨.const _,.const _⟩
    by_cases ho : n = 1
    · subst n; simp only [waves_one]; exact ⟨.const _,.const _⟩
    have hn : 2 ≤ n := by omega
    have hJ : Regular S (fun x => J (waves (u x)) n) := by
      unfold J
      apply Regular.sum
      intro j hj
      by_cases h : j = 0
      · subst j; simp only [waves_zero,Prod.snd_zero,mul_zero]; exact .const _
      exact (ih (n-j) (by omega)).1.mul (ih j (mem_range.mp hj)).2
    have hV : Regular S (fun x => V2 (waves (u x)) n) := by
      unfold V2
      apply Regular.sum
      intro j hj
      by_cases h : j = 0
      · subst j; simp only [waves_zero,Prod.snd_zero,mul_zero]; exact .const _
      exact (ih (n-j) (by omega)).2.mul (ih j (mem_range.mp hj)).2
    have hH := (hJ.add (hV.div_const 2)).div ((Regular.const 1).sub (hu.K n hn)) (hu.K_ne n hn)
    simp only [waves_step _ hn,waveStep]
    exact ⟨hH,hH.sub hJ⟩

private theorem forcing_regular (hu : Admissible p S u) {i : ℕ} (hi : i ≤ p)
    (ih : ∀ j < i, Regular S (fun x => (cols (u x) j).1) ∧
      Regular S (fun x => (cols (u x) j).2)) :
    Regular S (fun x => N (u x) (cols (u x)) i) ∧
    Regular S (fun x => force (u x) i) := by
  have hn : Regular S (fun x => N (u x) (cols (u x)) i) := by
    unfold N
    apply Regular.sum
    intro j hj
    obtain ⟨hh,hr⟩ := ih j (mem_range.mp hj)
    obtain ⟨hw,hv⟩ := hu.wave_regular (i-j)
    exact (hv.mul hh).add (hw.mul hr)
  refine ⟨hn,?_⟩
  unfold force F
  apply ((hu.L i hi).mul hn).add
  apply Regular.sum
  intro j hj
  exact (hu.wave_regular (i-j)).2.mul (ih j (mem_range.mp hj)).2

theorem column_regular (hu : Admissible p S u) (i : ℕ) (hi : i < p) :
    Regular S (fun x => (cols (u x) i).1) ∧ Regular S (fun x => (cols (u x) i).2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i = 0
    · subst i; simp only [cols_zero]; exact ⟨.const _,hu.L 0 (Nat.zero_le _)⟩
    have hpos : 0 < i := Nat.pos_of_ne_zero hz
    obtain ⟨hn,hf⟩ := hu.forcing_regular hi.le (fun j hj => ih j hj (hj.trans hi))
    have hh := hf.neg.div (hu.D i hpos hi) (hu.D_ne i hpos hi)
    simp only [cols_step _ hpos,colStep]
    exact ⟨hh,((hu.L i hi.le).mul hh).sub hn⟩

theorem force_regular (hu : Admissible p S u) :
    Regular S (fun x => force (u x) p) :=
  (hu.forcing_regular le_rfl hu.column_regular).2

end Admissible
end HPTBW.General
