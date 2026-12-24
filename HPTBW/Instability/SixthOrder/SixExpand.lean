import HPTBW.Instability.SixthOrder.SixRows

/-!
# Expansion of the detuned matrix entries (p = 4)

See `m2` and `m4`.
-/

noncomputable section
open Finset
namespace HPTBW.Six
open HPTBW.Five HPTBW.P4
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

private theorem ex1 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-1:ℤ) 1, f i = f (-1) + f 0 + f 1 := by
  rw [show Icc (-1:ℤ) 1 = {-1,0,1} by ext i; simp; omega]
  norm_num
  ring

private theorem ex2 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-2:ℤ) 2, f i = f (-2) + f (-1) + f 0 + f 1 + f 2 := by
  rw [show Icc (-2:ℤ) 2 = {-2,-1,0,1,2} by ext i; simp; omega]
  norm_num
  ring

private theorem ex3 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-3:ℤ) 3, f i = f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [show Icc (-3:ℤ) 3 = {-3,-2,-1,0,1,2,3} by ext i; simp; omega]
  norm_num
  ring

private theorem ex4 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-4:ℤ) 4, f i = f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Icc (-4:ℤ) 4 = {-4,-3,-2,-1,0,1,2,3,4} by ext i; simp; omega]
  norm_num
  ring

private theorem ex5 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-5:ℤ) 5, f i = f (-5) + f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Icc (-5:ℤ) 5 = {-5,-4,-3,-2,-1,0,1,2,3,4,5} by ext i; simp; omega]
  norm_num
  ring

private theorem ex6 (f : ℤ → ℂ) :
    ∑ i ∈ Icc (-6:ℤ) 6, f i = f (-6) + f (-5) + f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Icc (-6:ℤ) 6 = {-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6} by ext i; simp; omega]
  norm_num
  ring

theorem cvetaC0 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 0 = 0 := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]


theorem cvvelC0 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 0 = 0 := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]


theorem dlU0 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 0 = 0 := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM0 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 0 = 0 := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC1 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 1 = (etaC a 1 1:ℂ) * h 0 (j - (-1)) + (etaC a 1 1:ℂ) * h 0 (j - 1) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]


theorem cvvelC1 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 1 = (velC a 1 1:ℂ) * h 0 (j - (-1)) + (velC a 1 1:ℂ) * h 0 (j - 1) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]


theorem dlU1 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 1 = 0 := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM1 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 1 = 0 := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC2 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 2 = (etaC a 1 1:ℂ) * h 1 (j - (-1)) + (etaC a 1 1:ℂ) * h 1 (j - 1) + (etaC a 2 2:ℂ) * h 0 (j - (-2)) + (etaC a 2 0:ℂ) * h 0 (j - 0) + (etaC a 2 2:ℂ) * h 0 (j - 2) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_parity a (n:=2) (j:=(-1)) (by decide),etaC_parity a (n:=2) (j:=1) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem cvvelC2 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 2 = (velC a 1 1:ℂ) * h 1 (j - (-1)) + (velC a 1 1:ℂ) * h 1 (j - 1) + (velC a 2 2:ℂ) * h 0 (j - (-2)) + (velC a 2 0:ℂ) * h 0 (j - 0) + (velC a 2 2:ℂ) * h 0 (j - 2) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_parity a (n:=2) (j:=(-1)) (by decide),velC_parity a (n:=2) (j:=1) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem dlU2 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 2 = (u2 a c j:ℂ) * h 0 j := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM2 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 2 = (mass a c χ j 2:ℂ) * h 0 j := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC3 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 3 = (etaC a 1 1:ℂ) * h 2 (j - (-1)) + (etaC a 1 1:ℂ) * h 2 (j - 1) + (etaC a 2 2:ℂ) * h 1 (j - (-2)) + (etaC a 2 0:ℂ) * h 1 (j - 0) + (etaC a 2 2:ℂ) * h 1 (j - 2) + (etaC a 3 3:ℂ) * h 0 (j - (-3)) + (etaC a 3 1:ℂ) * h 0 (j - (-1)) + (etaC a 3 1:ℂ) * h 0 (j - 1) + (etaC a 3 3:ℂ) * h 0 (j - 3) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_parity a (n:=2) (j:=(-1)) (by decide),etaC_parity a (n:=2) (j:=1) (by decide),etaC_parity a (n:=3) (j:=(-2)) (by decide),etaC_parity a (n:=3) (j:=0) (by decide),etaC_parity a (n:=3) (j:=2) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem cvvelC3 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 3 = (velC a 1 1:ℂ) * h 2 (j - (-1)) + (velC a 1 1:ℂ) * h 2 (j - 1) + (velC a 2 2:ℂ) * h 1 (j - (-2)) + (velC a 2 0:ℂ) * h 1 (j - 0) + (velC a 2 2:ℂ) * h 1 (j - 2) + (velC a 3 3:ℂ) * h 0 (j - (-3)) + (velC a 3 1:ℂ) * h 0 (j - (-1)) + (velC a 3 1:ℂ) * h 0 (j - 1) + (velC a 3 3:ℂ) * h 0 (j - 3) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_parity a (n:=2) (j:=(-1)) (by decide),velC_parity a (n:=2) (j:=1) (by decide),velC_parity a (n:=3) (j:=(-2)) (by decide),velC_parity a (n:=3) (j:=0) (by decide),velC_parity a (n:=3) (j:=2) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem dlU3 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 3 = (u2 a c j:ℂ) * h 1 j := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM3 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 3 = (mass a c χ j 2:ℂ) * h 1 j := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC4 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 4 = (etaC a 1 1:ℂ) * h 3 (j - (-1)) + (etaC a 1 1:ℂ) * h 3 (j - 1) + (etaC a 2 2:ℂ) * h 2 (j - (-2)) + (etaC a 2 0:ℂ) * h 2 (j - 0) + (etaC a 2 2:ℂ) * h 2 (j - 2) + (etaC a 3 3:ℂ) * h 1 (j - (-3)) + (etaC a 3 1:ℂ) * h 1 (j - (-1)) + (etaC a 3 1:ℂ) * h 1 (j - 1) + (etaC a 3 3:ℂ) * h 1 (j - 3) + (etaC a 4 4:ℂ) * h 0 (j - (-4)) + (etaC a 4 2:ℂ) * h 0 (j - (-2)) + (etaC a 4 0:ℂ) * h 0 (j - 0) + (etaC a 4 2:ℂ) * h 0 (j - 2) + (etaC a 4 4:ℂ) * h 0 (j - 4) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_parity a (n:=2) (j:=(-1)) (by decide),etaC_parity a (n:=2) (j:=1) (by decide),etaC_parity a (n:=3) (j:=(-2)) (by decide),etaC_parity a (n:=3) (j:=0) (by decide),etaC_parity a (n:=3) (j:=2) (by decide),etaC_parity a (n:=4) (j:=(-3)) (by decide),etaC_parity a (n:=4) (j:=(-1)) (by decide),etaC_parity a (n:=4) (j:=1) (by decide),etaC_parity a (n:=4) (j:=3) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem cvvelC4 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 4 = (velC a 1 1:ℂ) * h 3 (j - (-1)) + (velC a 1 1:ℂ) * h 3 (j - 1) + (velC a 2 2:ℂ) * h 2 (j - (-2)) + (velC a 2 0:ℂ) * h 2 (j - 0) + (velC a 2 2:ℂ) * h 2 (j - 2) + (velC a 3 3:ℂ) * h 1 (j - (-3)) + (velC a 3 1:ℂ) * h 1 (j - (-1)) + (velC a 3 1:ℂ) * h 1 (j - 1) + (velC a 3 3:ℂ) * h 1 (j - 3) + (velC a 4 4:ℂ) * h 0 (j - (-4)) + (velC a 4 2:ℂ) * h 0 (j - (-2)) + (velC a 4 0:ℂ) * h 0 (j - 0) + (velC a 4 2:ℂ) * h 0 (j - 2) + (velC a 4 4:ℂ) * h 0 (j - 4) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_parity a (n:=2) (j:=(-1)) (by decide),velC_parity a (n:=2) (j:=1) (by decide),velC_parity a (n:=3) (j:=(-2)) (by decide),velC_parity a (n:=3) (j:=0) (by decide),velC_parity a (n:=3) (j:=2) (by decide),velC_parity a (n:=4) (j:=(-3)) (by decide),velC_parity a (n:=4) (j:=(-1)) (by decide),velC_parity a (n:=4) (j:=1) (by decide),velC_parity a (n:=4) (j:=3) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem dlU4 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 4 = (u2 a c j:ℂ) * h 2 j + (u4 a c j:ℂ) * h 0 j := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM4 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 4 = (mass a c χ j 2:ℂ) * h 2 j + (mass a c χ j 4:ℂ) * h 0 j := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC5 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 5 = (etaC a 1 1:ℂ) * h 4 (j - (-1)) + (etaC a 1 1:ℂ) * h 4 (j - 1) + (etaC a 2 2:ℂ) * h 3 (j - (-2)) + (etaC a 2 0:ℂ) * h 3 (j - 0) + (etaC a 2 2:ℂ) * h 3 (j - 2) + (etaC a 3 3:ℂ) * h 2 (j - (-3)) + (etaC a 3 1:ℂ) * h 2 (j - (-1)) + (etaC a 3 1:ℂ) * h 2 (j - 1) + (etaC a 3 3:ℂ) * h 2 (j - 3) + (etaC a 4 4:ℂ) * h 1 (j - (-4)) + (etaC a 4 2:ℂ) * h 1 (j - (-2)) + (etaC a 4 0:ℂ) * h 1 (j - 0) + (etaC a 4 2:ℂ) * h 1 (j - 2) + (etaC a 4 4:ℂ) * h 1 (j - 4) + (etaC a 5 5:ℂ) * h 0 (j - (-5)) + (etaC a 5 3:ℂ) * h 0 (j - (-3)) + (etaC a 5 1:ℂ) * h 0 (j - (-1)) + (etaC a 5 1:ℂ) * h 0 (j - 1) + (etaC a 5 3:ℂ) * h 0 (j - 3) + (etaC a 5 5:ℂ) * h 0 (j - 5) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_parity a (n:=2) (j:=(-1)) (by decide),etaC_parity a (n:=2) (j:=1) (by decide),etaC_parity a (n:=3) (j:=(-2)) (by decide),etaC_parity a (n:=3) (j:=0) (by decide),etaC_parity a (n:=3) (j:=2) (by decide),etaC_parity a (n:=4) (j:=(-3)) (by decide),etaC_parity a (n:=4) (j:=(-1)) (by decide),etaC_parity a (n:=4) (j:=1) (by decide),etaC_parity a (n:=4) (j:=3) (by decide),etaC_parity a (n:=5) (j:=(-4)) (by decide),etaC_parity a (n:=5) (j:=(-2)) (by decide),etaC_parity a (n:=5) (j:=0) (by decide),etaC_parity a (n:=5) (j:=2) (by decide),etaC_parity a (n:=5) (j:=4) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem cvvelC5 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 5 = (velC a 1 1:ℂ) * h 4 (j - (-1)) + (velC a 1 1:ℂ) * h 4 (j - 1) + (velC a 2 2:ℂ) * h 3 (j - (-2)) + (velC a 2 0:ℂ) * h 3 (j - 0) + (velC a 2 2:ℂ) * h 3 (j - 2) + (velC a 3 3:ℂ) * h 2 (j - (-3)) + (velC a 3 1:ℂ) * h 2 (j - (-1)) + (velC a 3 1:ℂ) * h 2 (j - 1) + (velC a 3 3:ℂ) * h 2 (j - 3) + (velC a 4 4:ℂ) * h 1 (j - (-4)) + (velC a 4 2:ℂ) * h 1 (j - (-2)) + (velC a 4 0:ℂ) * h 1 (j - 0) + (velC a 4 2:ℂ) * h 1 (j - 2) + (velC a 4 4:ℂ) * h 1 (j - 4) + (velC a 5 5:ℂ) * h 0 (j - (-5)) + (velC a 5 3:ℂ) * h 0 (j - (-3)) + (velC a 5 1:ℂ) * h 0 (j - (-1)) + (velC a 5 1:ℂ) * h 0 (j - 1) + (velC a 5 3:ℂ) * h 0 (j - 3) + (velC a 5 5:ℂ) * h 0 (j - 5) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_parity a (n:=2) (j:=(-1)) (by decide),velC_parity a (n:=2) (j:=1) (by decide),velC_parity a (n:=3) (j:=(-2)) (by decide),velC_parity a (n:=3) (j:=0) (by decide),velC_parity a (n:=3) (j:=2) (by decide),velC_parity a (n:=4) (j:=(-3)) (by decide),velC_parity a (n:=4) (j:=(-1)) (by decide),velC_parity a (n:=4) (j:=1) (by decide),velC_parity a (n:=4) (j:=3) (by decide),velC_parity a (n:=5) (j:=(-4)) (by decide),velC_parity a (n:=5) (j:=(-2)) (by decide),velC_parity a (n:=5) (j:=0) (by decide),velC_parity a (n:=5) (j:=2) (by decide),velC_parity a (n:=5) (j:=4) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem dlU5 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 5 = (u2 a c j:ℂ) * h 3 j + (u4 a c j:ℂ) * h 1 j := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM5 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 5 = (mass a c χ j 2:ℂ) * h 3 j + (mass a c χ j 4:ℂ) * h 1 j := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem cvetaC6 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (etaC a) h j 6 = (etaC a 1 1:ℂ) * h 5 (j - (-1)) + (etaC a 1 1:ℂ) * h 5 (j - 1) + (etaC a 2 2:ℂ) * h 4 (j - (-2)) + (etaC a 2 0:ℂ) * h 4 (j - 0) + (etaC a 2 2:ℂ) * h 4 (j - 2) + (etaC a 3 3:ℂ) * h 3 (j - (-3)) + (etaC a 3 1:ℂ) * h 3 (j - (-1)) + (etaC a 3 1:ℂ) * h 3 (j - 1) + (etaC a 3 3:ℂ) * h 3 (j - 3) + (etaC a 4 4:ℂ) * h 2 (j - (-4)) + (etaC a 4 2:ℂ) * h 2 (j - (-2)) + (etaC a 4 0:ℂ) * h 2 (j - 0) + (etaC a 4 2:ℂ) * h 2 (j - 2) + (etaC a 4 4:ℂ) * h 2 (j - 4) + (etaC a 5 5:ℂ) * h 1 (j - (-5)) + (etaC a 5 3:ℂ) * h 1 (j - (-3)) + (etaC a 5 1:ℂ) * h 1 (j - (-1)) + (etaC a 5 1:ℂ) * h 1 (j - 1) + (etaC a 5 3:ℂ) * h 1 (j - 3) + (etaC a 5 5:ℂ) * h 1 (j - 5) + (etaC a 6 6:ℂ) * h 0 (j - (-6)) + (etaC a 6 4:ℂ) * h 0 (j - (-4)) + (etaC a 6 2:ℂ) * h 0 (j - (-2)) + (etaC a 6 0:ℂ) * h 0 (j - 0) + (etaC a 6 2:ℂ) * h 0 (j - 2) + (etaC a 6 4:ℂ) * h 0 (j - 4) + (etaC a 6 6:ℂ) * h 0 (j - 6) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    etaC_parity a (n:=1) (j:=0) (by decide),etaC_parity a (n:=2) (j:=(-1)) (by decide),etaC_parity a (n:=2) (j:=1) (by decide),etaC_parity a (n:=3) (j:=(-2)) (by decide),etaC_parity a (n:=3) (j:=0) (by decide),etaC_parity a (n:=3) (j:=2) (by decide),etaC_parity a (n:=4) (j:=(-3)) (by decide),etaC_parity a (n:=4) (j:=(-1)) (by decide),etaC_parity a (n:=4) (j:=1) (by decide),etaC_parity a (n:=4) (j:=3) (by decide),etaC_parity a (n:=5) (j:=(-4)) (by decide),etaC_parity a (n:=5) (j:=(-2)) (by decide),etaC_parity a (n:=5) (j:=0) (by decide),etaC_parity a (n:=5) (j:=2) (by decide),etaC_parity a (n:=5) (j:=4) (by decide),etaC_parity a (n:=6) (j:=(-5)) (by decide),etaC_parity a (n:=6) (j:=(-3)) (by decide),etaC_parity a (n:=6) (j:=(-1)) (by decide),etaC_parity a (n:=6) (j:=1) (by decide),etaC_parity a (n:=6) (j:=3) (by decide),etaC_parity a (n:=6) (j:=5) (by decide),etaC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem cvvelC6 (a : ℝ) (h : Seq) (j : ℤ) :
    cv (velC a) h j 6 = (velC a 1 1:ℂ) * h 5 (j - (-1)) + (velC a 1 1:ℂ) * h 5 (j - 1) + (velC a 2 2:ℂ) * h 4 (j - (-2)) + (velC a 2 0:ℂ) * h 4 (j - 0) + (velC a 2 2:ℂ) * h 4 (j - 2) + (velC a 3 3:ℂ) * h 3 (j - (-3)) + (velC a 3 1:ℂ) * h 3 (j - (-1)) + (velC a 3 1:ℂ) * h 3 (j - 1) + (velC a 3 3:ℂ) * h 3 (j - 3) + (velC a 4 4:ℂ) * h 2 (j - (-4)) + (velC a 4 2:ℂ) * h 2 (j - (-2)) + (velC a 4 0:ℂ) * h 2 (j - 0) + (velC a 4 2:ℂ) * h 2 (j - 2) + (velC a 4 4:ℂ) * h 2 (j - 4) + (velC a 5 5:ℂ) * h 1 (j - (-5)) + (velC a 5 3:ℂ) * h 1 (j - (-3)) + (velC a 5 1:ℂ) * h 1 (j - (-1)) + (velC a 5 1:ℂ) * h 1 (j - 1) + (velC a 5 3:ℂ) * h 1 (j - 3) + (velC a 5 5:ℂ) * h 1 (j - 5) + (velC a 6 6:ℂ) * h 0 (j - (-6)) + (velC a 6 4:ℂ) * h 0 (j - (-4)) + (velC a 6 2:ℂ) * h 0 (j - (-2)) + (velC a 6 0:ℂ) * h 0 (j - 0) + (velC a 6 2:ℂ) * h 0 (j - 2) + (velC a 6 4:ℂ) * h 0 (j - 4) + (velC a 6 6:ℂ) * h 0 (j - 6) := by
  norm_num only [cv,sum_range_succ,sum_range_zero,ex1,ex2,ex3,ex4,ex5,ex6,
    velC_parity a (n:=1) (j:=0) (by decide),velC_parity a (n:=2) (j:=(-1)) (by decide),velC_parity a (n:=2) (j:=1) (by decide),velC_parity a (n:=3) (j:=(-2)) (by decide),velC_parity a (n:=3) (j:=0) (by decide),velC_parity a (n:=3) (j:=2) (by decide),velC_parity a (n:=4) (j:=(-3)) (by decide),velC_parity a (n:=4) (j:=(-1)) (by decide),velC_parity a (n:=4) (j:=1) (by decide),velC_parity a (n:=4) (j:=3) (by decide),velC_parity a (n:=5) (j:=(-4)) (by decide),velC_parity a (n:=5) (j:=(-2)) (by decide),velC_parity a (n:=5) (j:=0) (by decide),velC_parity a (n:=5) (j:=2) (by decide),velC_parity a (n:=5) (j:=4) (by decide),velC_parity a (n:=6) (j:=(-5)) (by decide),velC_parity a (n:=6) (j:=(-3)) (by decide),velC_parity a (n:=6) (j:=(-1)) (by decide),velC_parity a (n:=6) (j:=1) (by decide),velC_parity a (n:=6) (j:=3) (by decide),velC_parity a (n:=6) (j:=5) (by decide),velC_neg,Complex.ofReal_zero,zero_mul,zero_add,add_zero]
  ring

theorem dlU6 (a : ℝ) (c : Center) (z : ℂ) (h : Seq) (j : ℤ) :
    dl (uj a c j z) h j 6 = (u2 a c j:ℂ) * h 4 j + (u4 a c j:ℂ) * h 2 j + ((u6 a c j:ℂ) + z / (q0 a j:ℂ)) * h 0 j := by
  norm_num [dl,sum_range_succ,uj]

theorem dlM6 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (h : Seq) (j : ℤ) :
    dl (fun l => (mass a c χ j l:ℂ)) h j 6 = (mass a c χ j 2:ℂ) * h 4 j + (mass a c χ j 4:ℂ) * h 2 j + (mass a c χ j 6:ℂ) * h 0 j := by
  norm_num [dl,sum_range_succ,mass,kj,tauC_odd a (n:=1) (by decide),
    tauC_odd a (n:=3) (by decide),tauC_odd a (n:=5) (by decide)]

theorem m2 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (j : ℤ) :
    mass a c χ j 2 = kp a (q0 a j)*c.d + tauC a 2*scaledK a (q0 a j) := by
  norm_num [mass,sum_range_succ,kj]

theorem m4 (a : ℝ) (c : Center) (χ : ℤ → ℝ) (j : ℤ) :
    mass a c χ j 4 = kp a (q0 a j)*c.D + χ j*c.d^2 +
      tauC a 2*(kp a (q0 a j)*c.d) + tauC a 4*scaledK a (q0 a j) := by
  norm_num [mass,sum_range_succ,kj]

end HPTBW.Six
