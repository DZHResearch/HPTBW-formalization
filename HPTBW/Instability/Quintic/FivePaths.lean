import HPTBW.Instability.Quintic.FiveExpand
import HPTBW.Instability.Quintic.FiveRawSym

/-!
# Finite paths in the coefficient recurrence (p = 3)

See `g2r` and `g4r`.
-/

noncomputable section
open Finset
namespace HPTBW.Five
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

open Raw
def center (a D F : ℝ) : Center := ⟨v425 a,D,v420 a,F⟩
def u2r (a : ℝ) := u2 a (center a 0 0)
def u4r (a : ℝ) := u4 a (center a 0 0)
def g2r (a : ℝ) (j : ℤ) := kp a (q0 a j)*v425 a + tauC a 2*scaledK a (q0 a j)
def g4r (a : ℝ) (χ : ℤ → ℝ) (j : ℤ) := mass a (center a 0 0) χ j 4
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
def c0h3im1 (a : ℝ) : ℝ :=
  -((1-u0 a 0) * (u2r a 0 * (c0h1im1 a) + velC a 1 1 * (c0h2im2 a) + velC a 2 0 * (c0h1im1 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2im2 a) + etaC a 1 1 * (c0r2i0 a) + etaC a 2 0 * (c0r1im1 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a)) + (g2r a 0 * (c0h1im1 a) + u2r a 0 * (c0r1im1 a) + velC a 1 1 * (c0r2im2 a) + velC a 1 1 * (c0r2i0 a) + velC a 2 0 * (c0r1im1 a) + velC a 2 2 * (c0r1i1 a) + velC a 3 1 * (c0r0i0 a))) / gap a 0
def c0r3im1 (a : ℝ) : ℝ :=
  (1-u0 a 0) * (c0h3im1 a) - (u2r a 0 * (c0h1im1 a) + velC a 1 1 * (c0h2im2 a) + velC a 2 0 * (c0h1im1 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2im2 a) + etaC a 1 1 * (c0r2i0 a) + etaC a 2 0 * (c0r1im1 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a))
def c0h3i1 (a : ℝ) : ℝ :=
  -((1-u0 a (-2)) * (u2r a (-2) * (c0h1i1 a) + velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1im1 a) + velC a 2 0 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2i0 a) + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 2 0 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a)) + (g2r a (-2) * (c0h1i1 a) + u2r a (-2) * (c0r1i1 a) + velC a 1 1 * (c0r2i0 a) + velC a 1 1 * (c0r2i2 a) + velC a 2 2 * (c0r1im1 a) + velC a 2 0 * (c0r1i1 a) + velC a 3 1 * (c0r0i0 a))) / gap a (-2)
def c0r3i1 (a : ℝ) : ℝ :=
  (1-u0 a (-2)) * (c0h3i1 a) - (u2r a (-2) * (c0h1i1 a) + velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1im1 a) + velC a 2 0 * (c0h1i1 a) + velC a 3 1 + etaC a 1 1 * (c0r2i0 a) + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1im1 a) + etaC a 2 0 * (c0r1i1 a) + etaC a 3 1 * (c0r0i0 a))
def c0r3i3 (a : ℝ) : ℝ :=
  0 - (velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 3 + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 3 * (c0r0i0 a))
def c0L3i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (velC a 1 1 * (c0h2i2 a) + velC a 2 2 * (c0h1i1 a) + velC a 3 3 + etaC a 1 1 * (c0r2i2 a) + etaC a 2 2 * (c0r1i1 a) + etaC a 3 3 * (c0r0i0 a)) + (velC a 1 1 * (c0r2i2 a) + velC a 2 2 * (c0r1i1 a) + velC a 3 3 * (c0r0i0 a))
def c0h4i2 (a : ℝ) : ℝ :=
  -((1-u0 a (-3)) * (u2r a (-3) * (c0h2i2 a) + velC a 1 1 * (c0h3i1 a) + velC a 2 0 * (c0h2i2 a) + velC a 3 3 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3i1 a) + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 2 0 * (c0r2i2 a) + etaC a 3 3 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a)) + (g2r a (-3) * (c0h2i2 a) + u2r a (-3) * (c0r2i2 a) + velC a 1 1 * (c0r3i1 a) + velC a 1 1 * (c0r3i3 a) + velC a 2 2 * (c0r2i0 a) + velC a 2 0 * (c0r2i2 a) + velC a 3 3 * (c0r1im1 a) + velC a 3 1 * (c0r1i1 a) + velC a 4 2 * (c0r0i0 a))) / gap a (-3)
def c0r4i2 (a : ℝ) : ℝ :=
  (1-u0 a (-3)) * (c0h4i2 a) - (u2r a (-3) * (c0h2i2 a) + velC a 1 1 * (c0h3i1 a) + velC a 2 0 * (c0h2i2 a) + velC a 3 3 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 2 + etaC a 1 1 * (c0r3i1 a) + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i0 a) + etaC a 2 0 * (c0r2i2 a) + etaC a 3 3 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 2 * (c0r0i0 a))
def c0h4i4 (a : ℝ) : ℝ :=
  -((1-u0 a (-5)) * (velC a 2 2 * (c0h2i2 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 4 + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 4 * (c0r0i0 a)) + (velC a 1 1 * (c0r3i3 a) + velC a 2 2 * (c0r2i2 a) + velC a 3 3 * (c0r1i1 a) + velC a 4 4 * (c0r0i0 a))) / gap a (-5)
def c0r4i4 (a : ℝ) : ℝ :=
  (1-u0 a (-5)) * (c0h4i4 a) - (velC a 2 2 * (c0h2i2 a) + velC a 3 3 * (c0h1i1 a) + velC a 4 4 + etaC a 1 1 * (c0r3i3 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 3 * (c0r1i1 a) + etaC a 4 4 * (c0r0i0 a))
def c0L4i0 (a : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-1)) * (u4r a (-1) + velC a 1 1 * (c0h3im1 a) + velC a 1 1 * (c0h3i1 a) + velC a 2 2 * (c0h2im2 a) + velC a 2 2 * (c0h2i2 a) + velC a 3 1 * (c0h1im1 a) + velC a 3 1 * (c0h1i1 a) + velC a 4 0 + etaC a 1 1 * (c0r3im1 a) + etaC a 1 1 * (c0r3i1 a) + etaC a 2 2 * (c0r2im2 a) + etaC a 2 0 * (c0r2i0 a) + etaC a 2 2 * (c0r2i2 a) + etaC a 3 1 * (c0r1im1 a) + etaC a 3 1 * (c0r1i1 a) + etaC a 4 0 * (c0r0i0 a)) + (g4r a χ (-1) + u2r a (-1) * (c0r2i0 a) + u4r a (-1) * (c0r0i0 a) + velC a 1 1 * (c0r3im1 a) + velC a 1 1 * (c0r3i1 a) + velC a 2 2 * (c0r2im2 a) + velC a 2 0 * (c0r2i0 a) + velC a 2 2 * (c0r2i2 a) + velC a 3 1 * (c0r1im1 a) + velC a 3 1 * (c0r1i1 a) + velC a 4 0 * (c0r0i0 a))
def c0L5i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (velC a 1 1 * (c0h4i2 a) + velC a 1 1 * (c0h4i4 a) + velC a 2 2 * (c0h3i1 a) + velC a 3 1 * (c0h2i2 a) + velC a 4 4 * (c0h1im1 a) + velC a 4 2 * (c0h1i1 a) + velC a 5 3 + etaC a 1 1 * (c0r4i2 a) + etaC a 1 1 * (c0r4i4 a) + etaC a 2 2 * (c0r3i1 a) + etaC a 2 0 * (c0r3i3 a) + etaC a 3 3 * (c0r2i0 a) + etaC a 3 1 * (c0r2i2 a) + etaC a 4 4 * (c0r1im1 a) + etaC a 4 2 * (c0r1i1 a) + etaC a 5 3 * (c0r0i0 a)) + (u2r a (-4) * (c0r3i3 a) + velC a 1 1 * (c0r4i2 a) + velC a 1 1 * (c0r4i4 a) + velC a 2 2 * (c0r3i1 a) + velC a 2 0 * (c0r3i3 a) + velC a 3 3 * (c0r2i0 a) + velC a 3 1 * (c0r2i2 a) + velC a 4 4 * (c0r1im1 a) + velC a 4 2 * (c0r1i1 a) + velC a 5 3 * (c0r0i0 a))
def c3r0i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) - (0)
def c3h1i2 (a : ℝ) : ℝ :=
  -((1-u0 a (-3)) * (velC a 1 1 + etaC a 1 1 * (c3r0i3 a)) + (velC a 1 1 * (c3r0i3 a))) / gap a (-3)
def c3r1i2 (a : ℝ) : ℝ :=
  (1-u0 a (-3)) * (c3h1i2 a) - (velC a 1 1 + etaC a 1 1 * (c3r0i3 a))
def c3h1i4 (a : ℝ) : ℝ :=
  -((1-u0 a (-5)) * (velC a 1 1 + etaC a 1 1 * (c3r0i3 a)) + (velC a 1 1 * (c3r0i3 a))) / gap a (-5)
def c3r1i4 (a : ℝ) : ℝ :=
  (1-u0 a (-5)) * (c3h1i4 a) - (velC a 1 1 + etaC a 1 1 * (c3r0i3 a))
def c3h2i1 (a : ℝ) : ℝ :=
  -((1-u0 a (-2)) * (velC a 1 1 * (c3h1i2 a) + velC a 2 2 + etaC a 1 1 * (c3r1i2 a) + etaC a 2 2 * (c3r0i3 a)) + (velC a 1 1 * (c3r1i2 a) + velC a 2 2 * (c3r0i3 a))) / gap a (-2)
def c3r2i1 (a : ℝ) : ℝ :=
  (1-u0 a (-2)) * (c3h2i1 a) - (velC a 1 1 * (c3h1i2 a) + velC a 2 2 + etaC a 1 1 * (c3r1i2 a) + etaC a 2 2 * (c3r0i3 a))
def c3r2i3 (a : ℝ) : ℝ :=
  0 - (u2r a (-4) + velC a 1 1 * (c3h1i2 a) + velC a 1 1 * (c3h1i4 a) + velC a 2 0 + etaC a 1 1 * (c3r1i2 a) + etaC a 1 1 * (c3r1i4 a) + etaC a 2 0 * (c3r0i3 a))
def c3L2i3 (a : ℝ) : ℝ :=
  (1-u0 a (-4)) * (u2r a (-4) + velC a 1 1 * (c3h1i2 a) + velC a 1 1 * (c3h1i4 a) + velC a 2 0 + etaC a 1 1 * (c3r1i2 a) + etaC a 1 1 * (c3r1i4 a) + etaC a 2 0 * (c3r0i3 a)) + (g2r a (-4) + u2r a (-4) * (c3r0i3 a) + velC a 1 1 * (c3r1i2 a) + velC a 1 1 * (c3r1i4 a) + velC a 2 0 * (c3r0i3 a))
def c3h2i5 (a : ℝ) : ℝ :=
  -((1-u0 a (-6)) * (velC a 1 1 * (c3h1i4 a) + velC a 2 2 + etaC a 1 1 * (c3r1i4 a) + etaC a 2 2 * (c3r0i3 a)) + (velC a 1 1 * (c3r1i4 a) + velC a 2 2 * (c3r0i3 a))) / gap a (-6)
def c3r2i5 (a : ℝ) : ℝ :=
  (1-u0 a (-6)) * (c3h2i5 a) - (velC a 1 1 * (c3h1i4 a) + velC a 2 2 + etaC a 1 1 * (c3r1i4 a) + etaC a 2 2 * (c3r0i3 a))
def c3h3i2 (a : ℝ) : ℝ :=
  -((1-u0 a (-3)) * (u2r a (-3) * (c3h1i2 a) + velC a 1 1 * (c3h2i1 a) + velC a 2 0 * (c3h1i2 a) + velC a 2 2 * (c3h1i4 a) + velC a 3 1 + etaC a 1 1 * (c3r2i1 a) + etaC a 1 1 * (c3r2i3 a) + etaC a 2 0 * (c3r1i2 a) + etaC a 2 2 * (c3r1i4 a) + etaC a 3 1 * (c3r0i3 a)) + (g2r a (-3) * (c3h1i2 a) + u2r a (-3) * (c3r1i2 a) + velC a 1 1 * (c3r2i1 a) + velC a 1 1 * (c3r2i3 a) + velC a 2 0 * (c3r1i2 a) + velC a 2 2 * (c3r1i4 a) + velC a 3 1 * (c3r0i3 a))) / gap a (-3)
def c3r3i2 (a : ℝ) : ℝ :=
  (1-u0 a (-3)) * (c3h3i2 a) - (u2r a (-3) * (c3h1i2 a) + velC a 1 1 * (c3h2i1 a) + velC a 2 0 * (c3h1i2 a) + velC a 2 2 * (c3h1i4 a) + velC a 3 1 + etaC a 1 1 * (c3r2i1 a) + etaC a 1 1 * (c3r2i3 a) + etaC a 2 0 * (c3r1i2 a) + etaC a 2 2 * (c3r1i4 a) + etaC a 3 1 * (c3r0i3 a))
def c3h3i4 (a : ℝ) : ℝ :=
  -((1-u0 a (-5)) * (u2r a (-5) * (c3h1i4 a) + velC a 1 1 * (c3h2i5 a) + velC a 2 2 * (c3h1i2 a) + velC a 2 0 * (c3h1i4 a) + velC a 3 1 + etaC a 1 1 * (c3r2i3 a) + etaC a 1 1 * (c3r2i5 a) + etaC a 2 2 * (c3r1i2 a) + etaC a 2 0 * (c3r1i4 a) + etaC a 3 1 * (c3r0i3 a)) + (g2r a (-5) * (c3h1i4 a) + u2r a (-5) * (c3r1i4 a) + velC a 1 1 * (c3r2i3 a) + velC a 1 1 * (c3r2i5 a) + velC a 2 2 * (c3r1i2 a) + velC a 2 0 * (c3r1i4 a) + velC a 3 1 * (c3r0i3 a))) / gap a (-5)
def c3r3i4 (a : ℝ) : ℝ :=
  (1-u0 a (-5)) * (c3h3i4 a) - (u2r a (-5) * (c3h1i4 a) + velC a 1 1 * (c3h2i5 a) + velC a 2 2 * (c3h1i2 a) + velC a 2 0 * (c3h1i4 a) + velC a 3 1 + etaC a 1 1 * (c3r2i3 a) + etaC a 1 1 * (c3r2i5 a) + etaC a 2 2 * (c3r1i2 a) + etaC a 2 0 * (c3r1i4 a) + etaC a 3 1 * (c3r0i3 a))
def c3L4i3 (a : ℝ) (χ : ℤ → ℝ) : ℝ :=
  (1-u0 a (-4)) * (u4r a (-4) + velC a 1 1 * (c3h3i2 a) + velC a 1 1 * (c3h3i4 a) + velC a 2 2 * (c3h2i1 a) + velC a 2 2 * (c3h2i5 a) + velC a 3 1 * (c3h1i2 a) + velC a 3 1 * (c3h1i4 a) + velC a 4 0 + etaC a 1 1 * (c3r3i2 a) + etaC a 1 1 * (c3r3i4 a) + etaC a 2 2 * (c3r2i1 a) + etaC a 2 0 * (c3r2i3 a) + etaC a 2 2 * (c3r2i5 a) + etaC a 3 1 * (c3r1i2 a) + etaC a 3 1 * (c3r1i4 a) + etaC a 4 0 * (c3r0i3 a)) + (g4r a χ (-4) + u2r a (-4) * (c3r2i3 a) + u4r a (-4) * (c3r0i3 a) + velC a 1 1 * (c3r3i2 a) + velC a 1 1 * (c3r3i4 a) + velC a 2 2 * (c3r2i1 a) + velC a 2 0 * (c3r2i3 a) + velC a 2 2 * (c3r2i5 a) + velC a 3 1 * (c3r1i2 a) + velC a 3 1 * (c3r1i4 a) + velC a 4 0 * (c3r0i3 a))

end HPTBW.Five
