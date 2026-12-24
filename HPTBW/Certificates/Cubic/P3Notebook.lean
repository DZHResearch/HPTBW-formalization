import HPTBW.P3Correspondence

/-!
# Numerator and denominator identities from the notebook

See `pathR` and `num_identity`.
-/
/- Generated from hptbw_isolap3.nb by verification/p3_notebook.py. -/
noncomputable section
namespace HPTBW.CDT
open Paper Five
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

def savedNum (Alpha c_0 Mu_0 m n Omega_n Omega_1pn Omega_d1pm N_22 N_33 U_22 U_33 : ℝ) : ℝ :=
  6*Alpha^6*c_0^6*(Mu_0 + n)*(Mu_0 + n + 1)*(Mu_0 + n + 2) + 2*Alpha^5*c_0^5*(12*Alpha*(Mu_0 +
  n)*(U_22*(3*Mu_0 + 3*n + 4) + 4*U_33) + Omega_n*(Mu_0*(Mu_0*(11*Mu_0 + 33*n + 51) + 3*n*(11*n + 34)
  + 76) + N_22*(36*Mu_0 + 36*n) + 48*N_22 + 48*N_33 + (n + 1)*(n + 2)*(11*n + 18))) +
  Alpha^4*c_0^4*(8*Alpha*Omega_n*(U_22*(3*Mu_0 + 3*n + 4)*(11*Mu_0 + 11*n + 9) + U_33*(44*Mu_0 + 44*n
  + 12)) + Omega_n^2*(Mu_0*(Mu_0*(18*Mu_0 + 54*n + 109) + 54*n^2 + 218*n + 201) + N_22*(180*Mu_0 +
  180*n) + 248*N_22 + 320*N_33 + (n + 1)*(n + 2)*(18*n + 55)) + (Mu_0 + n)*(Omega_1pn^2*(Mu_0*(5*Mu_0
  + 10*n + 34) + 48*N_22 + (n + 2)*(5*n + 24)) + Omega_d1pm^2*(Mu_0 + n + 1)*(Mu_0 + n + 6))) +
  2*Alpha^3*c_0^3*(-4*Alpha*Omega_1pn^2*(Mu_0 + n)*(U_22*(Mu_0 + n) + 12*U_33) +
  2*Alpha*Omega_n^2*(U_22*(Mu_0*(76*Mu_0 + 152*n + 219) + n*(76*n + 219) + 160) + U_33*(126*Mu_0 +
  126*n + 72)) + Omega_1pn^2*Omega_n*(Mu_0*(Mu_0*(Mu_0 + 3*m + 3) + 3*n*(n + 8) + 32) + N_22*(20*Mu_0
  + 20*n) - 48*N_33 + (n + 2)*(n*(n + 10) + 12)) + Omega_d1pm^2*(-2*Alpha*(Mu_0 + n)*(U_22*(2*Mu_0 +
  2*n - 3) + 6*U_33) + Omega_n*(Mu_0*(Mu_0*(Mu_0 + 3*m) + 3*n*(n + 6) + 17) - N_22*(4*Mu_0 + 4*n) +
  6*N_22 - 12*N_33 + (n + 1)*(n*(n + 8) + 9))) + 2*Omega_n^3*(Mu_0*(Mu_0*(Mu_0 + 3*m) + 3*n*(n + 6) +
  20) + N_22*(40*Mu_0 + 40*n) + 57*N_22 + 102*N_33 + (n + 1)*(n + 2)*(n + 6))) +
  Alpha^2*c_0^2*(Omega_d1pm^2*(4*Alpha*Omega_n*(U_22*(-2*Mu_0*(3*Mu_0 + 6*n + 2) - 6*n^2 - 4*n - 9) -
  U_33*(16*Mu_0 + 16*n + 6)) + Omega_1pn^2*(Mu_0 + n)*(Mu_0 - 12*N_22 + n + 6) +
  Omega_n^2*(Mu_0*(4*Mu_0 + 8*n + 19) - N_22*(8*Mu_0 + 8*n) + 36*N_22 - 56*N_33 + (n + 1)*(4*n + 15)))
  + Omega_n*(8*Alpha*Omega_1pn^2*(U_22*(-Mu_0*(3*Mu_0 + 6*n + 11) - n*(3*n + 11) - 12) - U_33*(20*Mu_0
  + 20*n + 12)) + 4*Alpha*Omega_n^2*(U_22*(2*Mu_0 + 2*n + 3)*(18*Mu_0 + 18*n + 41) + U_33*(88*Mu_0 +
  88*n + 78)) + Omega_1pn^2*Omega_n*(Mu_0*(4*Mu_0 + 8*N_22 + 8*n + 23) + 8*N_22*m - 128*N_33 + (n +
  2)*(4*n + 15)) + Omega_n^3*(3*Mu_0*(Mu_0 + 2*n + 3) + N_22*(60*Mu_0 + 60*n) + 88*N_22 + 248*N_33 +
  (n + 2)*(3*n + 3)))) + 2*Alpha*c_0*(Omega_d1pm^2*(2*Alpha*Omega_1pn^2*(Mu_0 + n)*(U_22*(-2*Mu_0 -
  2*n - 9) + 6*U_33) + 2*Alpha*Omega_n^2*(U_22*(-Mu_0*(2*Mu_0 + 4*n + 3) - n*(2*n + 3) - 8) -
  U_33*(14*Mu_0 + 14*n + 12)) + Omega_1pn^2*Omega_n*(Mu_0*(1 - 4*N_22) - N_22*(4*n + 18) + 12*N_33 +
  m) + Omega_n^3*(Mu_0 + 14*N_22 - 20*N_33 + n + 1)) +
  Omega_n^2*(2*Alpha*Omega_1pn^2*(U_22*(-Mu_0*(2*Mu_0 + 4*n + 9) - n*(2*n + 9) - 8) - U_33*(22*Mu_0 +
  22*n + 24)) + 6*Alpha*Omega_n^2*(U_22*(Mu_0 + n + 4)*(2*Mu_0 + 2*n + 3) + U_33*(10*Mu_0 + 10*n +
  12)) + Omega_1pn^2*Omega_n*(Mu_0 + 10*N_22 - 28*N_33 + m - 1) + 2*Omega_n^3*(N_22*(2*Mu_0 + 2*n + 3)
  + 18*N_33))) + Omega_n*(-4*Alpha*Omega_1pn^2*Omega_d1pm^2*(U_22 - 2*U_33)*(2*Mu_0 + 2*n + 3) +
  4*Alpha*Omega_n^4*(U_22 + 2*U_33)*(2*Mu_0 + 2*n + 3) + 4*Alpha*Omega_n^2*(U_22*(Omega_1pn^2 -
  Omega_d1pm^2) - U_33*(Omega_1pn^2 + Omega_d1pm^2)*(4*Mu_0 + 4*n + 6)) + 8*N_33*Omega_n^5 +
  Omega_1pn^2*Omega_d1pm^2*Omega_n*(-8*N_22 + 8*N_33 + 1) + 4*Omega_n^3*(N_22 - 2*N_33)*(Omega_1pn^2 +
  Omega_d1pm^2))

def savedDen (Alpha c_0 Omega_n Omega_1pn Omega_2pn : ℝ) : ℝ :=
  (Alpha*c_0 + Omega_1pn + Omega_n)*(2*Alpha*c_0 - Omega_2pn + Omega_n)*(2*Alpha*c_0 + Omega_2pn +
  Omega_n)*(8*Alpha*c_0 - 8*Omega_1pn + 8*Omega_n)

def notebookN (a c x w h l N B U V : ℝ) :=
  savedNum a c (1-x) (-1) (-4) (a*c*(w-3)) (-(a*c)*h) (-(a*c)*l) N B (c*U) (c*V)

def notebookD (a c w h l : ℝ) :=
  savedDen a c (a*c*(w-3)) (-(a*c)*h) (-(a*c)*l)

def notebookValue (a c x w h l N B U V : ℝ) :=
  notebookN a c x w h l N B U V / notebookD a c w h l

theorem den_identity (a c w h l : ℝ) :
    notebookD a c w h l = 8*(a*c)^4 * (l^2-(1-w)^2) * (h^2-(2-w)^2) := by
  unfold notebookD savedDen
  ring

def pathR (x w d e N B U V : ℝ) :=
  residual ((3-w)/(x+3))
    (forcing (-w/x) ((1-w)/(x+1)) ((2-w)/(x+2)) d e (1/2) N B (1/2) U V)

theorem num_identity (a c x w h l d e N B U V : ℝ)
    (hx : 0 < x) (hd : d ≠ 0) (he : e ≠ 0)
    (hl : l^2 = d*(x+1)^2+(1-w)^2) (hh : h^2 = e*(x+2)^2+(2-w)^2) :
    notebookN a c x w h l N B U V =
      8*(a*c)^6 * d*(x+1)^2 * e*(x+2)^2 * x*(x+3)*pathR x w d e N B U V := by
  have h1 : 0 < x+1 := by linarith
  have h2 : 0 < x+2 := by linarith
  have h3 : 0 < x+3 := by linarith
  unfold notebookN savedNum pathR residual forcing
  dsimp only
  simp only [mul_pow,neg_sq,hl,hh]
  field_simp
  ring

end HPTBW.CDT
