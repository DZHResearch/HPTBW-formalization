import HPTBW.Foundations.Model
import Mathlib.Analysis.Complex.Basic

/-!
# Reflection of Fourier eigenpairs

See `Eigen.mirror`.
-/

noncomputable section
open scoped ComplexConjugate
namespace HPTBW.Paper

/-- Conjugate the coefficients without reversing the index. The real
Fourier matrix is multiplied by i, so this reflects across the imaginary axis. -/
theorem Eigen.mirror {α e μ : ℝ} {S : Stokes} {l : ℂ} (h : Eigen α S e μ l) :
    Eigen α S e μ (-conj l) := by
  obtain ⟨v,hv,hn,he⟩ := h
  let w : Vector := fun j => (conj (v j).1, conj (v j).2)
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa [H1,w] using hv
  · intro hw
    apply hn
    funext j
    have hj := congrFun hw j
    simpa [w, Prod.mk.injEq, Prod.ext_iff] using hj
  · have hc (f : Profile) (g : ℤ → ℂ) (j : ℤ) :
        conj (cross f g j) = cross f (fun k => conj (g k)) j := by
      simp [cross,Complex.conj_tsum]
    funext j
    have h₁ := congrArg (fun z : ℂ × ℂ => -(conj z.1)) (congrFun he j)
    have h₂ := congrArg (fun z : ℂ × ℂ => -(conj z.2)) (congrFun he j)
    apply Prod.ext
    · simpa [linearized,w,hc] using h₁
    · simpa [linearized,w,hc,-Complex.ofReal_tanh,sub_eq_add_neg,add_comm] using h₂

end HPTBW.Paper
