import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Opposite signs of the two off-diagonal couplings

See `numerator_pos` and `sign`.
-/

noncomputable section
namespace HPTBW
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def bound (u : R) := 2 - 4*u + u^2
def b (u : R) := 4*u^4 - 16*u^3 + 27*u^2 - 28*u + 12
def N (x u : R) :=
  2*(1-u)*x^3 + b u*x^2 +
  (-8*u^5 + 48*u^4 - 92*u^3 + 74*u^2 - 24*u)*x +
  3*u^6 - 26*u^5 + 74*u^4 - 76*u^3 + 24*u^2

def F (x u : R) := N x u / (8*x*(1-u)*(u+x)*(x+2))
def Sn (x u g : R) := g*(x+2)^2*F x u/(2-u)
def Sm (x u g : R) := -(g*x^2*F x u/u)

def c (u : R) := -14*u^5 + 63*u^4 - 92*u^3 + 74*u^2 - 24*u
def posPoly (u : R) :=
  let h := 1-2*u
  576*h^8 + 7584*h^7*u + 42300*h^6*u^2 + 130968*h^5*u^3 +
  246068*h^4*u^4 + 286208*h^3*u^5 + 199959*h^2*u^6 + 76158*h*u^7 + 12096*u^8

omit [LinearOrder R] [IsStrictOrderedRing R] in
set_option maxHeartbeats 1600000 in
theorem identity (x u : R) :
    4*b u*N x u =
    4*b u*(9*u^4*(bound u-x) + 2*(1-u)*(x-u^2)^2*(x+2*u^2)) +
    (2*b u*x+c u)^2 + u^2*(1-2*u)*posPoly u := by
  unfold N b bound c posPoly
  ring

theorem numerator_pos {x u : R} (hx : 0 < x) (hu : 0 < u)
    (hl : u^2 < x) (hr : x < bound u) : 0 < N x u := by
  have h : 0 < 1-2*u := by unfold bound at hr; linarith
  have h₁ : 0 < 1-u := by linarith
  have h₂ : 0 < bound u-x := sub_pos.mpr hr
  have hb : 0 < b u := by
    rw [show b u = ((1-2*u)^4 + 4*(1-2*u)^3 + 9*(1-2*u)^2 +
        22*(1-2*u) + 12)/4 by unfold b; ring]
    positivity
  have hp : 0 < posPoly u := by unfold posPoly; positivity
  have hm : 0 < 4*b u*N x u := by
    rw [identity]
    positivity
  exact pos_of_mul_pos_right hm (by positivity)

theorem sign (x u g : R) (hx : 0 < x) (hu : 0 < u) (hg : 0 < g)
    (hl : u^2 < x) (hr : x < bound u) : Sn x u g * Sm x u g < 0 := by
  have h₁ : 0 < 1-u := by unfold bound at hr; linarith
  have h₂ : 0 < 2-u := by linarith
  have hn := numerator_pos hx hu hl hr
  have hf : 0 < F x u := by unfold F; positivity
  unfold Sn Sm
  exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))

#print b
#print N
#print F
#print Sn
#print Sm
#print bound
#check sign
#print axioms sign
end HPTBW
