import HPTBW.Instability.SixthOrder.SixExpand

/-!
# Finite paths in the coefficient recurrence (p = 4)

See `g4r` and `g6r`.
-/

noncomputable section
open Finset
namespace HPTBW.Six
open HPTBW.Five HPTBW.P4
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

def center (a D F X W : ℝ) : Center := ⟨node500 a,D,node495 a,F,X,W⟩
def u2r (a : ℝ) := u2 a (center a 0 0 0 0)
def u4r (a D F : ℝ) := u4 a (center a D F 0 0)
def u6r (a D F : ℝ) := u6 a (center a D F 0 0)
def g2r (a : ℝ) (j : ℤ) := kp a (q0 a j)*node500 a + tauC a 2*scaledK a (q0 a j)
def g4r (a D F : ℝ) (χ : ℤ → ℝ) (j : ℤ) := mass a (center a D F 0 0) χ j 4
def g6r (a D F : ℝ) (χ : ℤ → ℝ) (j : ℤ) := mass a (center a D F 0 0) χ j 6
set_option linter.unusedVariables false
def c0r0i0 (a : ℝ) : ℝ :=
  (1-u0 a (-1)) - (0)
def c0h1im1 (a : ℝ) : ℝ :=
  -((1-u0 a 0) * (velC a 1 1 + etaC a 1 1 * (c0r0i0 a)) + (velC a 1 1 * (c0r0i0 a))) / gap a 0
def c0r1im1 (a : ℝ) : ℝ :=
  (1-u0 a 0) * (c0h1im1 a) - (velC a 1 1 + etaC a 1 1 * (c0r0i0 a))
def c0h1i1 (a : ℝ) : ℝ :=
  -((1-u0 a (-2)) * (velC a 1 1 + etaC a 1 1 * (c0r0i0 a)) + (velC a 1 1 * (c0r0i0 a))) / gap a (-2)
def c0r1i1 (a : ℝ) : ℝ :=
  (1-u0 a (-2)) * (c0h1i1 a) - (velC a 1 1 + etaC a 1 1 * (c0r0i0 a))
def c0h2im2 (a : ℝ) : ℝ :=
  -((1-u0 a 1) * (velC a 1 1 * (c0h1im1 a) + velC a 2 2 + etaC a 1 1 * (c0r1im1 a) + etaC a 2 2 * (c0r0i0 a)) + (velC a 1 1 * (c0r1im1 a) + velC a 2 2 * (c0r0i0 a))) / gap a 1
def c0r2im2 (a : ℝ) : ℝ :=
  (1-u0 a 1) * (c0h2im2 a) - (velC a 1 1 * (c0h1im1 a) + velC a 2 2 + etaC a 1 1 * (c0r1im1 a) + etaC a 2 2 * (c0r0i0 a))
def c0r2i0 (a : ℝ) : ℝ :=
  0 - (u2r a (-1) + velC a 1 1 * (c0h1im1 a) + velC a 1 1 * (c0h1i1 a) + velC a 2 0 + etaC a 1 1 * (c0r1im1 a) + etaC a 1 1 * (c0r1i1 a) + etaC a 2 0 * (c0r0i0 a))
def c0L2i0 (a : ℝ) : ℝ :=
  (1-u0 a (-1)) * (u2r a (-1) + velC a 1 1 * (c0h1im1 a) + velC a 1 1 * (c0h1i1 a) + velC a 2 0 + etaC a 1 1 * (c0r1im1 a) + etaC a 1 1 * (c0r1i1 a) + etaC a 2 0 * (c0r0i0 a)) + (g2r a (-1) + u2r a (-1) * (c0r0i0 a) + velC a 1 1 * (c0r1im1 a) + velC a 1 1 * (c0r1i1 a) + velC a 2 0 * (c0r0i0 a))
def c0h2i2 (a : ℝ) : ℝ :=
  -((1-u0 a (-3)) * (velC a 1 1 * (c0h1i1 a) + velC a 2 2 + etaC a 1 1 * (c0r1i1 a) + etaC a 2 2 * (c0r0i0 a)) + (velC a 1 1 * (c0r1i1 a) + velC a 2 2 * (c0r0i0 a))) / gap a (-3)
def c0r2i2 (a : ℝ) : ℝ :=
  (1-u0 a (-3)) * (c0h2i2 a) - (velC a 1 1 * (c0h1i1 a) + velC a 2 2 + etaC a 1 1 * (c0r1i1 a) + etaC a 2 2 * (c0r0i0 a))
def c0h3im3 (a : ℝ) : ℝ :=
  -((1-u0 a 2) * (velC a 1 1 * (c0h2im2 a) + velC a 2 2 * (c0h1im1 a) + velC a 3 3 + etaC a 1 1 * (c0r2im2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 3 3 * (c0r0i0 a)) + (velC a 1 1 * (c0r2im2 a) + velC a 2 2 * (c0r1im1 a) + velC a 3 3 * (c0r0i0 a))) / gap a 2
def c0r3im3 (a : ℝ) : ℝ :=
  (1-u0 a 2) * (c0h3im3 a) - (velC a 1 1 * (c0h2im2 a) + velC a 2 2 * (c0h1im1 a) + velC a 3 3 + etaC a 1 1 * (c0r2im2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 3 3 * (c0r0i0 a))
def c0h3im1 (a : ℝ) : ℝ :=
  -((1-u0 a 0) * (u2r a 0 * (c0h1im1 a) + velC a 1 1 * (c0h2im2 a) + velC a 2 0 * (c0h1im1 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2im2 a) + etaC a 1 1 * (c0r2i0 a) + etaC a 2 0 * (c0r1im1 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a)) + (g2r a 0 * (c0h1im1 a) + u2r a 0 * (c0r1im1 a) + velC a 1 1 * (c0r2im2 a) + velC a 1 1 * (c0r2i0 a) + velC a 2 0 * (c0r1im1 a) + velC a 2 2 * (c0r1i1 a) + velC a 3 1 * (c0r0i0 a))) / gap a 0
def c0r3im1 (a : ℝ) : ℝ :=
  (1-u0 a 0) * (c0h3im1 a) - (u2r a 0 * (c0h1im1 a) + velC a 1 1 * (c0h2im2 a) + velC a 2 0 * (c0h1im1 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2im2 a) + etaC a 1 1 * (c0r2i0 a) + etaC a 2 0 * (c0r1im1 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a))
def c0h3i1 (a : ℝ) : ℝ :=
  -((1-u0 a (-2)) * (u2r a (-2) * (c0h1i1 a) + velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1im1 a) + velC a 2 0 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2i0 a) + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 2 0 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a)) + (g2r a (-2) * (c0h1i1 a) + u2r a (-2) * (c0r1i1 a) + velC a 1 1 * (c0r2i0 a) + velC a 1 1 * (c0r2i2 a) + velC a 2 2 * (c0r1im1 a) + velC a 2 0 * (c0r1i1 a) + velC a 3 1 * (c0r0i0 a))) / gap a (-2)
def c0r3i1 (a : ℝ) : ℝ :=
  (1-u0 a (-2)) * (c0h3i1 a) - (u2r a (-2) * (c0h1i1 a) + velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1im1 a) + velC a 2 0 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2i0 a) + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 2 0 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a))
def c0h3i3 (a : ℝ) : ℝ :=
  -((1-u0 a (-4)) * (velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 3 + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 3 * (c0r0i0 a)) + (velC a 1 1 * (c0r2i2 a) + velC a 2 2 * (c0r1i1 a) + velC a 3 3 * (c0r0i0 a))) / gap a (-4)
def c0r3i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (c0h3i3 a) - (velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 3 + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 3 * (c0r0i0 a))
def c0h4im2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a 1) * (u2r a 1 * (c0h2im2 a) + velC a 1 1 * (c0h3im3 a) + velC a 1 1 * (c0h3im1 a) + velC a 2 0 * (c0h2im2 a) + velC a 3 1 * (c0h1im1 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3im3 a) + etaC a 1 1 * (c0r3im1 a) + etaC a 2 0 * (c0r2im2 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 3 1 * (c0r1im1 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a)) + (g2r a 1 * (c0h2im2 a) + u2r a 1 * (c0r2im2 a) + velC a 1 1 * (c0r3im3 a) + velC a 1 1 * (c0r3im1 a) + velC a 2 0 * (c0r2im2 a) + velC a 2 2 * (c0r2i0 a) + velC a 3 1 * (c0r1im1 a) + velC a 3 3 * (c0r1i1 a) + velC a 4 2 * (c0r0i0 a))) / gap a 1
def c0r4im2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a 1) * (c0h4im2 a D F χ) - (u2r a 1 * (c0h2im2 a) + velC a 1 1 * (c0h3im3 a) + velC a 1 1 * (c0h3im1 a) + velC a 2 0 * (c0h2im2 a) + velC a 3 1 * (c0h1im1 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3im3 a) + etaC a 1 1 * (c0r3im1 a) + etaC a 2 0 * (c0r2im2 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 3 1 * (c0r1im1 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a))
def c0r4i0 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  0 - (u4r a D F (-1) + velC a 1 1 * (c0h3im1 a) + velC a 1 1 * (c0h3i1 a) + velC a 2 2 * (c0h2im2 a) + velC a 2 2 * (c0h2i2 a) + velC a 3 1 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 0 + etaC a 1 1 * (c0r3im1 a) + etaC a 1 1 * (c0r3i1 a) + etaC a 2 2 * (c0r2im2 a) + etaC a 2 0 * (c0r2i0 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 1 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 0 * (c0r0i0 a))
def c0L4i0 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-1)) * (u4r a 0 0 (-1) + velC a 1 1 * (c0h3im1 a) + velC a 1 1 * (c0h3i1 a) + velC a 2 2 * (c0h2im2 a) + velC a 2 2 * (c0h2i2 a) + velC a 3 1 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 0 + etaC a 1 1 * (c0r3im1 a) + etaC a 1 1 * (c0r3i1 a) + etaC a 2 2 * (c0r2im2 a) + etaC a 2 0 * (c0r2i0 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 1 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 0 * (c0r0i0 a)) + (g4r a 0 0 χ (-1) + u2r a (-1) * (c0r2i0 a) + u4r a 0 0 (-1) * (c0r0i0 a) + velC a 1 1 * (c0r3im1 a) + velC a 1 1 * (c0r3i1 a) + velC a 2 2 * (c0r2im2 a) + velC a 2 0 * (c0r2i0 a) + velC a 2 2 * (c0r2i2 a) + velC a 3 1 * (c0r1im1 a) + velC a 3 1 * (c0r1i1 a) + velC a 4 0 * (c0r0i0 a))
def c0h4i2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-3)) * (u2r a (-3) * (c0h2i2 a) + velC a 1 1 * (c0h3i1 a) + velC a 1 1 * (c0h3i3 a) + velC a 2 0 * (c0h2i2 a) + velC a 3 3 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3i1 a) + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 2 0 * (c0r2i2 a) + etaC a 3 3 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a)) + (g2r a (-3) * (c0h2i2 a) + u2r a (-3) * (c0r2i2 a) + velC a 1 1 * (c0r3i1 a) + velC a 1 1 * (c0r3i3 a) + velC a 2 2 * (c0r2i0 a) + velC a 2 0 * (c0r2i2 a) + velC a 3 3 * (c0r1im1 a) + velC a 3 1 * (c0r1i1 a) + velC a 4 2 * (c0r0i0 a))) / gap a (-3)
def c0r4i2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-3)) * (c0h4i2 a D F χ) - (u2r a (-3) * (c0h2i2 a) + velC a 1 1 * (c0h3i1 a) + velC a 1 1 * (c0h3i3 a) + velC a 2 0 * (c0h2i2 a) + velC a 3 3 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3i1 a) + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 2 0 * (c0r2i2 a) + etaC a 3 3 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a))
def c0r4i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  0 - (velC a 1 1 * (c0h3i3 a) + velC a 2 2 * (c0h2i2 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 4 + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 4 * (c0r0i0 a))
def c0L4i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-5)) * (velC a 1 1 * (c0h3i3 a) + velC a 2 2 * (c0h2i2 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 4 + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 4 * (c0r0i0 a)) + (velC a 1 1 * (c0r3i3 a) + velC a 2 2 * (c0r2i2 a) + velC a 3 3 * (c0r1i1 a) + velC a 4 4 * (c0r0i0 a))
def c0h5im1 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a 0) * (u2r a 0 * (c0h3im1 a) + u4r a D F 0 * (c0h1im1 a) + velC a 1 1 * (c0h4im2 a D F χ) + velC a 2 2 * (c0h3im3 a) + velC a 2 0 * (c0h3im1 a) + velC a 2 2 * (c0h3i1 a) + velC a 3 1 * (c0h2im2 a) + velC a 3 3 * (c0h2i2 a) + velC a 4 0 * (c0h1im1 a) + velC a 4 2 * (c0h1i1 a) + velC a 5 1 + etaC a 1 1 * (c0r4im2 a D F χ) + etaC a 1 1 * (c0r4i0 a D F χ) + etaC a 2 2 * (c0r3im3 a) + etaC a 2 0 * (c0r3im1 a) + etaC a 2 2 * (c0r3i1 a) + etaC a 3 1 * (c0r2im2 a) + etaC a 3 1 * (c0r2i0 a) + etaC a 3 3 * (c0r2i2 a) + etaC a 4 0 * (c0r1im1 a) + etaC a 4 2 * (c0r1i1 a) + etaC a 5 1 * (c0r0i0 a)) + (g2r a 0 * (c0h3im1 a) + g4r a D F χ 0 * (c0h1im1 a) + u2r a 0 * (c0r3im1 a) + u4r a D F 0 * (c0r1im1 a) + velC a 1 1 * (c0r4im2 a D F χ) + velC a 1 1 * (c0r4i0 a D F χ) + velC a 2 2 * (c0r3im3 a) + velC a 2 0 * (c0r3im1 a) + velC a 2 2 * (c0r3i1 a) + velC a 3 1 * (c0r2im2 a) + velC a 3 1 * (c0r2i0 a) + velC a 3 3 * (c0r2i2 a) + velC a 4 0 * (c0r1im1 a) + velC a 4 2 * (c0r1i1 a) + velC a 5 1 * (c0r0i0 a))) / gap a 0
def c0r5im1 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a 0) * (c0h5im1 a D F χ) - (u2r a 0 * (c0h3im1 a) + u4r a D F 0 * (c0h1im1 a) + velC a 1 1 * (c0h4im2 a D F χ) + velC a 2 2 * (c0h3im3 a) + velC a 2 0 * (c0h3im1 a) + velC a 2 2 * (c0h3i1 a) + velC a 3 1 * (c0h2im2 a) + velC a 3 3 * (c0h2i2 a) + velC a 4 0 * (c0h1im1 a) + velC a 4 2 * (c0h1i1 a) + velC a 5 1 + etaC a 1 1 * (c0r4im2 a D F χ) + etaC a 1 1 * (c0r4i0 a D F χ) + etaC a 2 2 * (c0r3im3 a) + etaC a 2 0 * (c0r3im1 a) + etaC a 2 2 * (c0r3i1 a) + etaC a 3 1 * (c0r2im2 a) + etaC a 3 1 * (c0r2i0 a) + etaC a 3 3 * (c0r2i2 a) + etaC a 4 0 * (c0r1im1 a) + etaC a 4 2 * (c0r1i1 a) + etaC a 5 1 * (c0r0i0 a))
def c0h5i1 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-2)) * (u2r a (-2) * (c0h3i1 a) + u4r a D F (-2) * (c0h1i1 a) + velC a 1 1 * (c0h4i2 a D F χ) + velC a 2 2 * (c0h3im1 a) + velC a 2 0 * (c0h3i1 a) + velC a 2 2 * (c0h3i3 a) + velC a 3 3 * (c0h2im2 a) + velC a 3 1 * (c0h2i2 a) + velC a 4 2 * (c0h1im1 a) + velC a 4 0 * (c0h1i1 a) + velC a 5 1 + etaC a 1 1 * (c0r4i0 a D F χ) + etaC a 1 1 * (c0r4i2 a D F χ) + etaC a 2 2 * (c0r3im1 a) + etaC a 2 0 * (c0r3i1 a) + etaC a 2 2 * (c0r3i3 a) + etaC a 3 3 * (c0r2im2 a) + etaC a 3 1 * (c0r2i0 a) + etaC a 3 1 * (c0r2i2 a) + etaC a 4 2 * (c0r1im1 a) + etaC a 4 0 * (c0r1i1 a) + etaC a 5 1 * (c0r0i0 a)) + (g2r a (-2) * (c0h3i1 a) + g4r a D F χ (-2) * (c0h1i1 a) + u2r a (-2) * (c0r3i1 a) + u4r a D F (-2) * (c0r1i1 a) + velC a 1 1 * (c0r4i0 a D F χ) + velC a 1 1 * (c0r4i2 a D F χ) + velC a 2 2 * (c0r3im1 a) + velC a 2 0 * (c0r3i1 a) + velC a 2 2 * (c0r3i3 a) + velC a 3 3 * (c0r2im2 a) + velC a 3 1 * (c0r2i0 a) + velC a 3 1 * (c0r2i2 a) + velC a 4 2 * (c0r1im1 a) + velC a 4 0 * (c0r1i1 a) + velC a 5 1 * (c0r0i0 a))) / gap a (-2)
def c0r5i1 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-2)) * (c0h5i1 a D F χ) - (u2r a (-2) * (c0h3i1 a) + u4r a D F (-2) * (c0h1i1 a) + velC a 1 1 * (c0h4i2 a D F χ) + velC a 2 2 * (c0h3im1 a) + velC a 2 0 * (c0h3i1 a) + velC a 2 2 * (c0h3i3 a) + velC a 3 3 * (c0h2im2 a) + velC a 3 1 * (c0h2i2 a) + velC a 4 2 * (c0h1im1 a) + velC a 4 0 * (c0h1i1 a) + velC a 5 1 + etaC a 1 1 * (c0r4i0 a D F χ) + etaC a 1 1 * (c0r4i2 a D F χ) + etaC a 2 2 * (c0r3im1 a) + etaC a 2 0 * (c0r3i1 a) + etaC a 2 2 * (c0r3i3 a) + etaC a 3 3 * (c0r2im2 a) + etaC a 3 1 * (c0r2i0 a) + etaC a 3 1 * (c0r2i2 a) + etaC a 4 2 * (c0r1im1 a) + etaC a 4 0 * (c0r1i1 a) + etaC a 5 1 * (c0r0i0 a))
def c0h5i3 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-4)) * (u2r a (-4) * (c0h3i3 a) + velC a 1 1 * (c0h4i2 a D F χ) + velC a 2 2 * (c0h3i1 a) + velC a 2 0 * (c0h3i3 a) + velC a 3 1 * (c0h2i2 a) + velC a 4 4 * (c0h1im1 a) + velC a 4 2 * (c0h1i1 a) + velC a 5 3 + etaC a 1 1 * (c0r4i2 a D F χ) + etaC a 1 1 * (c0r4i4 a D F χ) + etaC a 2 2 * (c0r3i1 a) + etaC a 2 0 * (c0r3i3 a) + etaC a 3 3 * (c0r2i0 a) + etaC a 3 1 * (c0r2i2 a) + etaC a 4 4 * (c0r1im1 a) + etaC a 4 2 * (c0r1i1 a) + etaC a 5 3 * (c0r0i0 a)) + (g2r a (-4) * (c0h3i3 a) + u2r a (-4) * (c0r3i3 a) + velC a 1 1 * (c0r4i2 a D F χ) + velC a 1 1 * (c0r4i4 a D F χ) + velC a 2 2 * (c0r3i1 a) + velC a 2 0 * (c0r3i3 a) + velC a 3 3 * (c0r2i0 a) + velC a 3 1 * (c0r2i2 a) + velC a 4 4 * (c0r1im1 a) + velC a 4 2 * (c0r1i1 a) + velC a 5 3 * (c0r0i0 a))) / gap a (-4)
def c0r5i3 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-4)) * (c0h5i3 a D F χ) - (u2r a (-4) * (c0h3i3 a) + velC a 1 1 * (c0h4i2 a D F χ) + velC a 2 2 * (c0h3i1 a) + velC a 2 0 * (c0h3i3 a) + velC a 3 1 * (c0h2i2 a) + velC a 4 4 * (c0h1im1 a) + velC a 4 2 * (c0h1i1 a) + velC a 5 3 + etaC a 1 1 * (c0r4i2 a D F χ) + etaC a 1 1 * (c0r4i4 a D F χ) + etaC a 2 2 * (c0r3i1 a) + etaC a 2 0 * (c0r3i3 a) + etaC a 3 3 * (c0r2i0 a) + etaC a 3 1 * (c0r2i2 a) + etaC a 4 4 * (c0r1im1 a) + etaC a 4 2 * (c0r1i1 a) + etaC a 5 3 * (c0r0i0 a))
def c0h5i5 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-6)) * (velC a 2 2 * (c0h3i3 a) + velC a 3 3 * (c0h2i2 a) + velC a 4 4 * (c0h1i1 a) + velC a 5 5 + etaC a 1 1 * (c0r4i4 a D F χ) + etaC a 2 2 * (c0r3i3 a) + etaC a 3 3 * (c0r2i2 a) + etaC a 4 4 * (c0r1i1 a) + etaC a 5 5 * (c0r0i0 a)) + (velC a 1 1 * (c0r4i4 a D F χ) + velC a 2 2 * (c0r3i3 a) + velC a 3 3 * (c0r2i2 a) + velC a 4 4 * (c0r1i1 a) + velC a 5 5 * (c0r0i0 a))) / gap a (-6)
def c0r5i5 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-6)) * (c0h5i5 a D F χ) - (velC a 2 2 * (c0h3i3 a) + velC a 3 3 * (c0h2i2 a) + velC a 4 4 * (c0h1i1 a) + velC a 5 5 + etaC a 1 1 * (c0r4i4 a D F χ) + etaC a 2 2 * (c0r3i3 a) + etaC a 3 3 * (c0r2i2 a) + etaC a 4 4 * (c0r1i1 a) + etaC a 5 5 * (c0r0i0 a))
def c0L6i0 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-1)) * (u6r a D F (-1) + velC a 1 1 * (c0h5im1 a D F χ) + velC a 1 1 * (c0h5i1 a D F χ) + velC a 2 2 * (c0h4im2 a D F χ) + velC a 2 2 * (c0h4i2 a D F χ) + velC a 3 3 * (c0h3im3 a) + velC a 3 1 * (c0h3im1 a) + velC a 3 1 * (c0h3i1 a) + velC a 3 3 * (c0h3i3 a) + velC a 4 2 * (c0h2im2 a) + velC a 4 2 * (c0h2i2 a) + velC a 5 1 * (c0h1im1 a) + velC a 5 1 * (c0h1i1 a) + velC a 6 0 + etaC a 1 1 * (c0r5im1 a D F χ) + etaC a 1 1 * (c0r5i1 a D F χ) + etaC a 2 2 * (c0r4im2 a D F χ) + etaC a 2 0 * (c0r4i0 a D F χ) + etaC a 2 2 * (c0r4i2 a D F χ) + etaC a 3 3 * (c0r3im3 a) + etaC a 3 1 * (c0r3im1 a) + etaC a 3 1 * (c0r3i1 a) + etaC a 3 3 * (c0r3i3 a) + etaC a 4 2 * (c0r2im2 a) + etaC a 4 0 * (c0r2i0 a) + etaC a 4 2 * (c0r2i2 a) + etaC a 5 1 * (c0r1im1 a) + etaC a 5 1 * (c0r1i1 a) + etaC a 6 0 * (c0r0i0 a)) + (g6r a D F χ (-1) + u2r a (-1) * (c0r4i0 a D F χ) + u4r a D F (-1) * (c0r2i0 a) + u6r a D F (-1) * (c0r0i0 a) + velC a 1 1 * (c0r5im1 a D F χ) + velC a 1 1 * (c0r5i1 a D F χ) + velC a 2 2 * (c0r4im2 a D F χ) + velC a 2 0 * (c0r4i0 a D F χ) + velC a 2 2 * (c0r4i2 a D F χ) + velC a 3 3 * (c0r3im3 a) + velC a 3 1 * (c0r3im1 a) + velC a 3 1 * (c0r3i1 a) + velC a 3 3 * (c0r3i3 a) + velC a 4 2 * (c0r2im2 a) + velC a 4 0 * (c0r2i0 a) + velC a 4 2 * (c0r2i2 a) + velC a 5 1 * (c0r1im1 a) + velC a 5 1 * (c0r1i1 a) + velC a 6 0 * (c0r0i0 a))
def c0L6i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-5)) * (velC a 1 1 * (c0h5i3 a D F χ) + velC a 1 1 * (c0h5i5 a D F χ) + velC a 2 2 * (c0h4i2 a D F χ) + velC a 3 3 * (c0h3i1 a) + velC a 3 1 * (c0h3i3 a) + velC a 4 2 * (c0h2i2 a) + velC a 5 5 * (c0h1im1 a) + velC a 5 3 * (c0h1i1 a) + velC a 6 4 + etaC a 1 1 * (c0r5i3 a D F χ) + etaC a 1 1 * (c0r5i5 a D F χ) + etaC a 2 2 * (c0r4i2 a D F χ) + etaC a 2 0 * (c0r4i4 a D F χ) + etaC a 3 3 * (c0r3i1 a) + etaC a 3 1 * (c0r3i3 a) + etaC a 4 4 * (c0r2i0 a) + etaC a 4 2 * (c0r2i2 a) + etaC a 5 5 * (c0r1im1 a) + etaC a 5 3 * (c0r1i1 a) + etaC a 6 4 * (c0r0i0 a)) + (u2r a (-5) * (c0r4i4 a D F χ) + velC a 1 1 * (c0r5i3 a D F χ) + velC a 1 1 * (c0r5i5 a D F χ) + velC a 2 2 * (c0r4i2 a D F χ) + velC a 2 0 * (c0r4i4 a D F χ) + velC a 3 3 * (c0r3i1 a) + velC a 3 1 * (c0r3i3 a) + velC a 4 4 * (c0r2i0 a) + velC a 4 2 * (c0r2i2 a) + velC a 5 5 * (c0r1im1 a) + velC a 5 3 * (c0r1i1 a) + velC a 6 4 * (c0r0i0 a))
def c4r0i4 (a : ℝ) : ℝ :=
  (1-u0 a (-5)) - (0)
def c4h1i3 (a : ℝ) : ℝ :=
  -((1-u0 a (-4)) * (velC a 1 1 + etaC a 1 1 * (c4r0i4 a)) + (velC a 1 1 * (c4r0i4 a))) / gap a (-4)
def c4r1i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (c4h1i3 a) - (velC a 1 1 + etaC a 1 1 * (c4r0i4 a))
def c4h1i5 (a : ℝ) : ℝ :=
  -((1-u0 a (-6)) * (velC a 1 1 + etaC a 1 1 * (c4r0i4 a)) + (velC a 1 1 * (c4r0i4 a))) / gap a (-6)
def c4r1i5 (a : ℝ) : ℝ :=
  (1-u0 a (-6)) * (c4h1i5 a) - (velC a 1 1 + etaC a 1 1 * (c4r0i4 a))
def c4h2i2 (a : ℝ) : ℝ :=
  -((1-u0 a (-3)) * (velC a 1 1 * (c4h1i3 a) + velC a 2 2 + etaC a 1 1 * (c4r1i3 a) + etaC a 2 2 * (c4r0i4 a)) + (velC a 1 1 * (c4r1i3 a) + velC a 2 2 * (c4r0i4 a))) / gap a (-3)
def c4r2i2 (a : ℝ) : ℝ :=
  (1-u0 a (-3)) * (c4h2i2 a) - (velC a 1 1 * (c4h1i3 a) + velC a 2 2 + etaC a 1 1 * (c4r1i3 a) + etaC a 2 2 * (c4r0i4 a))
def c4r2i4 (a : ℝ) : ℝ :=
  0 - (u2r a (-5) + velC a 1 1 * (c4h1i3 a) + velC a 1 1 * (c4h1i5 a) + velC a 2 0 + etaC a 1 1 * (c4r1i3 a) + etaC a 1 1 * (c4r1i5 a) + etaC a 2 0 * (c4r0i4 a))
def c4L2i4 (a : ℝ) : ℝ :=
  (1-u0 a (-5)) * (u2r a (-5) + velC a 1 1 * (c4h1i3 a) + velC a 1 1 * (c4h1i5 a) + velC a 2 0 + etaC a 1 1 * (c4r1i3 a) + etaC a 1 1 * (c4r1i5 a) + etaC a 2 0 * (c4r0i4 a)) + (g2r a (-5) + u2r a (-5) * (c4r0i4 a) + velC a 1 1 * (c4r1i3 a) + velC a 1 1 * (c4r1i5 a) + velC a 2 0 * (c4r0i4 a))
def c4h2i6 (a : ℝ) : ℝ :=
  -((1-u0 a (-7)) * (velC a 1 1 * (c4h1i5 a) + velC a 2 2 + etaC a 1 1 * (c4r1i5 a) + etaC a 2 2 * (c4r0i4 a)) + (velC a 1 1 * (c4r1i5 a) + velC a 2 2 * (c4r0i4 a))) / gap a (-7)
def c4r2i6 (a : ℝ) : ℝ :=
  (1-u0 a (-7)) * (c4h2i6 a) - (velC a 1 1 * (c4h1i5 a) + velC a 2 2 + etaC a 1 1 * (c4r1i5 a) + etaC a 2 2 * (c4r0i4 a))
def c4h3i1 (a : ℝ) : ℝ :=
  -((1-u0 a (-2)) * (velC a 1 1 * (c4h2i2 a) + velC a 2 2 * (c4h1i3 a) + velC a 3 3 + etaC a 1 1 * (c4r2i2 a) + etaC a 2 2 * (c4r1i3 a) + etaC a 3 3 * (c4r0i4 a)) + (velC a 1 1 * (c4r2i2 a) + velC a 2 2 * (c4r1i3 a) + velC a 3 3 * (c4r0i4 a))) / gap a (-2)
def c4r3i1 (a : ℝ) : ℝ :=
  (1-u0 a (-2)) * (c4h3i1 a) - (velC a 1 1 * (c4h2i2 a) + velC a 2 2 * (c4h1i3 a) + velC a 3 3 + etaC a 1 1 * (c4r2i2 a) + etaC a 2 2 * (c4r1i3 a) + etaC a 3 3 * (c4r0i4 a))
def c4h3i3 (a : ℝ) : ℝ :=
  -((1-u0 a (-4)) * (u2r a (-4) * (c4h1i3 a) + velC a 1 1 * (c4h2i2 a) + velC a 2 0 * (c4h1i3 a) + velC a 2 2 * (c4h1i5 a) + velC a 3 1 + etaC a 1 1 * (c4r2i2 a) + etaC a 1 1 * (c4r2i4 a) + etaC a 2 0 * (c4r1i3 a) + etaC a 2 2 * (c4r1i5 a) + etaC a 3 1 * (c4r0i4 a)) + (g2r a (-4) * (c4h1i3 a) + u2r a (-4) * (c4r1i3 a) + velC a 1 1 * (c4r2i2 a) + velC a 1 1 * (c4r2i4 a) + velC a 2 0 * (c4r1i3 a) + velC a 2 2 * (c4r1i5 a) + velC a 3 1 * (c4r0i4 a))) / gap a (-4)
def c4r3i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (c4h3i3 a) - (u2r a (-4) * (c4h1i3 a) + velC a 1 1 * (c4h2i2 a) + velC a 2 0 * (c4h1i3 a) + velC a 2 2 * (c4h1i5 a) + velC a 3 1 + etaC a 1 1 * (c4r2i2 a) + etaC a 1 1 * (c4r2i4 a) + etaC a 2 0 * (c4r1i3 a) + etaC a 2 2 * (c4r1i5 a) + etaC a 3 1 * (c4r0i4 a))
def c4h3i5 (a : ℝ) : ℝ :=
  -((1-u0 a (-6)) * (u2r a (-6) * (c4h1i5 a) + velC a 1 1 * (c4h2i6 a) + velC a 2 2 * (c4h1i3 a) + velC a 2 0 * (c4h1i5 a) + velC a 3 1 + etaC a 1 1 * (c4r2i4 a) + etaC a 1 1 * (c4r2i6 a) + etaC a 2 2 * (c4r1i3 a) + etaC a 2 0 * (c4r1i5 a) + etaC a 3 1 * (c4r0i4 a)) + (g2r a (-6) * (c4h1i5 a) + u2r a (-6) * (c4r1i5 a) + velC a 1 1 * (c4r2i4 a) + velC a 1 1 * (c4r2i6 a) + velC a 2 2 * (c4r1i3 a) + velC a 2 0 * (c4r1i5 a) + velC a 3 1 * (c4r0i4 a))) / gap a (-6)
def c4r3i5 (a : ℝ) : ℝ :=
  (1-u0 a (-6)) * (c4h3i5 a) - (u2r a (-6) * (c4h1i5 a) + velC a 1 1 * (c4h2i6 a) + velC a 2 2 * (c4h1i3 a) + velC a 2 0 * (c4h1i5 a) + velC a 3 1 + etaC a 1 1 * (c4r2i4 a) + etaC a 1 1 * (c4r2i6 a) + etaC a 2 2 * (c4r1i3 a) + etaC a 2 0 * (c4r1i5 a) + etaC a 3 1 * (c4r0i4 a))
def c4h3i7 (a : ℝ) : ℝ :=
  -((1-u0 a (-8)) * (velC a 1 1 * (c4h2i6 a) + velC a 2 2 * (c4h1i5 a) + velC a 3 3 + etaC a 1 1 * (c4r2i6 a) + etaC a 2 2 * (c4r1i5 a) + etaC a 3 3 * (c4r0i4 a)) + (velC a 1 1 * (c4r2i6 a) + velC a 2 2 * (c4r1i5 a) + velC a 3 3 * (c4r0i4 a))) / gap a (-8)
def c4r3i7 (a : ℝ) : ℝ :=
  (1-u0 a (-8)) * (c4h3i7 a) - (velC a 1 1 * (c4h2i6 a) + velC a 2 2 * (c4h1i5 a) + velC a 3 3 + etaC a 1 1 * (c4r2i6 a) + etaC a 2 2 * (c4r1i5 a) + etaC a 3 3 * (c4r0i4 a))
def c4h4i2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-3)) * (u2r a (-3) * (c4h2i2 a) + velC a 1 1 * (c4h3i1 a) + velC a 1 1 * (c4h3i3 a) + velC a 2 0 * (c4h2i2 a) + velC a 3 1 * (c4h1i3 a) + velC a 3 3 * (c4h1i5 a) + velC a 4 2 + etaC a 1 1 * (c4r3i1 a) + etaC a 1 1 * (c4r3i3 a) + etaC a 2 0 * (c4r2i2 a) + etaC a 2 2 * (c4r2i4 a) + etaC a 3 1 * (c4r1i3 a) + etaC a 3 3 * (c4r1i5 a) + etaC a 4 2 * (c4r0i4 a)) + (g2r a (-3) * (c4h2i2 a) + u2r a (-3) * (c4r2i2 a) + velC a 1 1 * (c4r3i1 a) + velC a 1 1 * (c4r3i3 a) + velC a 2 0 * (c4r2i2 a) + velC a 2 2 * (c4r2i4 a) + velC a 3 1 * (c4r1i3 a) + velC a 3 3 * (c4r1i5 a) + velC a 4 2 * (c4r0i4 a))) / gap a (-3)
def c4r4i2 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-3)) * (c4h4i2 a D F χ) - (u2r a (-3) * (c4h2i2 a) + velC a 1 1 * (c4h3i1 a) + velC a 1 1 * (c4h3i3 a) + velC a 2 0 * (c4h2i2 a) + velC a 3 1 * (c4h1i3 a) + velC a 3 3 * (c4h1i5 a) + velC a 4 2 + etaC a 1 1 * (c4r3i1 a) + etaC a 1 1 * (c4r3i3 a) + etaC a 2 0 * (c4r2i2 a) + etaC a 2 2 * (c4r2i4 a) + etaC a 3 1 * (c4r1i3 a) + etaC a 3 3 * (c4r1i5 a) + etaC a 4 2 * (c4r0i4 a))
def c4r4i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  0 - (u4r a D F (-5) + velC a 1 1 * (c4h3i3 a) + velC a 1 1 * (c4h3i5 a) + velC a 2 2 * (c4h2i2 a) + velC a 2 2 * (c4h2i6 a) + velC a 3 1 * (c4h1i3 a) + velC a 3 1 * (c4h1i5 a) + velC a 4 0 + etaC a 1 1 * (c4r3i3 a) + etaC a 1 1 * (c4r3i5 a) + etaC a 2 2 * (c4r2i2 a) + etaC a 2 0 * (c4r2i4 a) + etaC a 2 2 * (c4r2i6 a) + etaC a 3 1 * (c4r1i3 a) + etaC a 3 1 * (c4r1i5 a) + etaC a 4 0 * (c4r0i4 a))
def c4L4i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-5)) * (u4r a 0 0 (-5) + velC a 1 1 * (c4h3i3 a) + velC a 1 1 * (c4h3i5 a) + velC a 2 2 * (c4h2i2 a) + velC a 2 2 * (c4h2i6 a) + velC a 3 1 * (c4h1i3 a) + velC a 3 1 * (c4h1i5 a) + velC a 4 0 + etaC a 1 1 * (c4r3i3 a) + etaC a 1 1 * (c4r3i5 a) + etaC a 2 2 * (c4r2i2 a) + etaC a 2 0 * (c4r2i4 a) + etaC a 2 2 * (c4r2i6 a) + etaC a 3 1 * (c4r1i3 a) + etaC a 3 1 * (c4r1i5 a) + etaC a 4 0 * (c4r0i4 a)) + (g4r a 0 0 χ (-5) + u2r a (-5) * (c4r2i4 a) + u4r a 0 0 (-5) * (c4r0i4 a) + velC a 1 1 * (c4r3i3 a) + velC a 1 1 * (c4r3i5 a) + velC a 2 2 * (c4r2i2 a) + velC a 2 0 * (c4r2i4 a) + velC a 2 2 * (c4r2i6 a) + velC a 3 1 * (c4r1i3 a) + velC a 3 1 * (c4r1i5 a) + velC a 4 0 * (c4r0i4 a))
def c4h4i6 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-7)) * (u2r a (-7) * (c4h2i6 a) + velC a 1 1 * (c4h3i5 a) + velC a 1 1 * (c4h3i7 a) + velC a 2 0 * (c4h2i6 a) + velC a 3 3 * (c4h1i3 a) + velC a 3 1 * (c4h1i5 a) + velC a 4 2 + etaC a 1 1 * (c4r3i5 a) + etaC a 1 1 * (c4r3i7 a) + etaC a 2 2 * (c4r2i4 a) + etaC a 2 0 * (c4r2i6 a) + etaC a 3 3 * (c4r1i3 a) + etaC a 3 1 * (c4r1i5 a) + etaC a 4 2 * (c4r0i4 a)) + (g2r a (-7) * (c4h2i6 a) + u2r a (-7) * (c4r2i6 a) + velC a 1 1 * (c4r3i5 a) + velC a 1 1 * (c4r3i7 a) + velC a 2 2 * (c4r2i4 a) + velC a 2 0 * (c4r2i6 a) + velC a 3 3 * (c4r1i3 a) + velC a 3 1 * (c4r1i5 a) + velC a 4 2 * (c4r0i4 a))) / gap a (-7)
def c4r4i6 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-7)) * (c4h4i6 a D F χ) - (u2r a (-7) * (c4h2i6 a) + velC a 1 1 * (c4h3i5 a) + velC a 1 1 * (c4h3i7 a) + velC a 2 0 * (c4h2i6 a) + velC a 3 3 * (c4h1i3 a) + velC a 3 1 * (c4h1i5 a) + velC a 4 2 + etaC a 1 1 * (c4r3i5 a) + etaC a 1 1 * (c4r3i7 a) + etaC a 2 2 * (c4r2i4 a) + etaC a 2 0 * (c4r2i6 a) + etaC a 3 3 * (c4r1i3 a) + etaC a 3 1 * (c4r1i5 a) + etaC a 4 2 * (c4r0i4 a))
def c4h5i3 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-4)) * (u2r a (-4) * (c4h3i3 a) + u4r a D F (-4) * (c4h1i3 a) + velC a 1 1 * (c4h4i2 a D F χ) + velC a 2 2 * (c4h3i1 a) + velC a 2 0 * (c4h3i3 a) + velC a 2 2 * (c4h3i5 a) + velC a 3 1 * (c4h2i2 a) + velC a 3 3 * (c4h2i6 a) + velC a 4 0 * (c4h1i3 a) + velC a 4 2 * (c4h1i5 a) + velC a 5 1 + etaC a 1 1 * (c4r4i2 a D F χ) + etaC a 1 1 * (c4r4i4 a D F χ) + etaC a 2 2 * (c4r3i1 a) + etaC a 2 0 * (c4r3i3 a) + etaC a 2 2 * (c4r3i5 a) + etaC a 3 1 * (c4r2i2 a) + etaC a 3 1 * (c4r2i4 a) + etaC a 3 3 * (c4r2i6 a) + etaC a 4 0 * (c4r1i3 a) + etaC a 4 2 * (c4r1i5 a) + etaC a 5 1 * (c4r0i4 a)) + (g2r a (-4) * (c4h3i3 a) + g4r a D F χ (-4) * (c4h1i3 a) + u2r a (-4) * (c4r3i3 a) + u4r a D F (-4) * (c4r1i3 a) + velC a 1 1 * (c4r4i2 a D F χ) + velC a 1 1 * (c4r4i4 a D F χ) + velC a 2 2 * (c4r3i1 a) + velC a 2 0 * (c4r3i3 a) + velC a 2 2 * (c4r3i5 a) + velC a 3 1 * (c4r2i2 a) + velC a 3 1 * (c4r2i4 a) + velC a 3 3 * (c4r2i6 a) + velC a 4 0 * (c4r1i3 a) + velC a 4 2 * (c4r1i5 a) + velC a 5 1 * (c4r0i4 a))) / gap a (-4)
def c4r5i3 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-4)) * (c4h5i3 a D F χ) - (u2r a (-4) * (c4h3i3 a) + u4r a D F (-4) * (c4h1i3 a) + velC a 1 1 * (c4h4i2 a D F χ) + velC a 2 2 * (c4h3i1 a) + velC a 2 0 * (c4h3i3 a) + velC a 2 2 * (c4h3i5 a) + velC a 3 1 * (c4h2i2 a) + velC a 3 3 * (c4h2i6 a) + velC a 4 0 * (c4h1i3 a) + velC a 4 2 * (c4h1i5 a) + velC a 5 1 + etaC a 1 1 * (c4r4i2 a D F χ) + etaC a 1 1 * (c4r4i4 a D F χ) + etaC a 2 2 * (c4r3i1 a) + etaC a 2 0 * (c4r3i3 a) + etaC a 2 2 * (c4r3i5 a) + etaC a 3 1 * (c4r2i2 a) + etaC a 3 1 * (c4r2i4 a) + etaC a 3 3 * (c4r2i6 a) + etaC a 4 0 * (c4r1i3 a) + etaC a 4 2 * (c4r1i5 a) + etaC a 5 1 * (c4r0i4 a))
def c4h5i5 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  -((1-u0 a (-6)) * (u2r a (-6) * (c4h3i5 a) + u4r a D F (-6) * (c4h1i5 a) + velC a 1 1 * (c4h4i6 a D F χ) + velC a 2 2 * (c4h3i3 a) + velC a 2 0 * (c4h3i5 a) + velC a 2 2 * (c4h3i7 a) + velC a 3 3 * (c4h2i2 a) + velC a 3 1 * (c4h2i6 a) + velC a 4 2 * (c4h1i3 a) + velC a 4 0 * (c4h1i5 a) + velC a 5 1 + etaC a 1 1 * (c4r4i4 a D F χ) + etaC a 1 1 * (c4r4i6 a D F χ) + etaC a 2 2 * (c4r3i3 a) + etaC a 2 0 * (c4r3i5 a) + etaC a 2 2 * (c4r3i7 a) + etaC a 3 3 * (c4r2i2 a) + etaC a 3 1 * (c4r2i4 a) + etaC a 3 1 * (c4r2i6 a) + etaC a 4 2 * (c4r1i3 a) + etaC a 4 0 * (c4r1i5 a) + etaC a 5 1 * (c4r0i4 a)) + (g2r a (-6) * (c4h3i5 a) + g4r a D F χ (-6) * (c4h1i5 a) + u2r a (-6) * (c4r3i5 a) + u4r a D F (-6) * (c4r1i5 a) + velC a 1 1 * (c4r4i4 a D F χ) + velC a 1 1 * (c4r4i6 a D F χ) + velC a 2 2 * (c4r3i3 a) + velC a 2 0 * (c4r3i5 a) + velC a 2 2 * (c4r3i7 a) + velC a 3 3 * (c4r2i2 a) + velC a 3 1 * (c4r2i4 a) + velC a 3 1 * (c4r2i6 a) + velC a 4 2 * (c4r1i3 a) + velC a 4 0 * (c4r1i5 a) + velC a 5 1 * (c4r0i4 a))) / gap a (-6)
def c4r5i5 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-6)) * (c4h5i5 a D F χ) - (u2r a (-6) * (c4h3i5 a) + u4r a D F (-6) * (c4h1i5 a) + velC a 1 1 * (c4h4i6 a D F χ) + velC a 2 2 * (c4h3i3 a) + velC a 2 0 * (c4h3i5 a) + velC a 2 2 * (c4h3i7 a) + velC a 3 3 * (c4h2i2 a) + velC a 3 1 * (c4h2i6 a) + velC a 4 2 * (c4h1i3 a) + velC a 4 0 * (c4h1i5 a) + velC a 5 1 + etaC a 1 1 * (c4r4i4 a D F χ) + etaC a 1 1 * (c4r4i6 a D F χ) + etaC a 2 2 * (c4r3i3 a) + etaC a 2 0 * (c4r3i5 a) + etaC a 2 2 * (c4r3i7 a) + etaC a 3 3 * (c4r2i2 a) + etaC a 3 1 * (c4r2i4 a) + etaC a 3 1 * (c4r2i6 a) + etaC a 4 2 * (c4r1i3 a) + etaC a 4 0 * (c4r1i5 a) + etaC a 5 1 * (c4r0i4 a))
def c4L6i4 (a : ℝ) (D F : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-5)) * (u6r a D F (-5) + velC a 1 1 * (c4h5i3 a D F χ) + velC a 1 1 * (c4h5i5 a D F χ) + velC a 2 2 * (c4h4i2 a D F χ) + velC a 2 2 * (c4h4i6 a D F χ) + velC a 3 3 * (c4h3i1 a) + velC a 3 1 * (c4h3i3 a) + velC a 3 1 * (c4h3i5 a) + velC a 3 3 * (c4h3i7 a) + velC a 4 2 * (c4h2i2 a) + velC a 4 2 * (c4h2i6 a) + velC a 5 1 * (c4h1i3 a) + velC a 5 1 * (c4h1i5 a) + velC a 6 0 + etaC a 1 1 * (c4r5i3 a D F χ) + etaC a 1 1 * (c4r5i5 a D F χ) + etaC a 2 2 * (c4r4i2 a D F χ) + etaC a 2 0 * (c4r4i4 a D F χ) + etaC a 2 2 * (c4r4i6 a D F χ) + etaC a 3 3 * (c4r3i1 a) + etaC a 3 1 * (c4r3i3 a) + etaC a 3 1 * (c4r3i5 a) + etaC a 3 3 * (c4r3i7 a) + etaC a 4 2 * (c4r2i2 a) + etaC a 4 0 * (c4r2i4 a) + etaC a 4 2 * (c4r2i6 a) + etaC a 5 1 * (c4r1i3 a) + etaC a 5 1 * (c4r1i5 a) + etaC a 6 0 * (c4r0i4 a)) + (g6r a D F χ (-5) + u2r a (-5) * (c4r4i4 a D F χ) + u4r a D F (-5) * (c4r2i4 a) + u6r a D F (-5) * (c4r0i4 a) + velC a 1 1 * (c4r5i3 a D F χ) + velC a 1 1 * (c4r5i5 a D F χ) + velC a 2 2 * (c4r4i2 a D F χ) + velC a 2 0 * (c4r4i4 a D F χ) + velC a 2 2 * (c4r4i6 a D F χ) + velC a 3 3 * (c4r3i1 a) + velC a 3 1 * (c4r3i3 a) + velC a 3 1 * (c4r3i5 a) + velC a 3 3 * (c4r3i7 a) + velC a 4 2 * (c4r2i2 a) + velC a 4 0 * (c4r2i4 a) + velC a 4 2 * (c4r2i6 a) + velC a 5 1 * (c4r1i3 a) + velC a 5 1 * (c4r1i5 a) + velC a 6 0 * (c4r0i4 a))

end HPTBW.Six
