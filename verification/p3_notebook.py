"""Translate saved Output 15112–15982 into a Lean expression.

Pass the pinned zip or .nb used by p3_cdt.py. SymPy parses the boxes and
orders arithmetic. No substitution of the collision, normalization of
physical quantities, or polynomial identity is delegated to SymPy.
"""
from generated_source import write_generated
from p3_cdt import notebook,sp,Path,sys
import textwrap
def emit(e):
    return textwrap.fill(str(e).replace('**','^'),width=102,initial_indent='  ',
                         subsequent_indent='  ',break_long_words=False,break_on_hyphens=False)
def generate(path):
    s=notebook(path)[2]
    n,d=sp.fraction(s)
    assert str(d).startswith('(Alpha*c_0 + Omega_1pn + Omega_n)')
    src="""import HPTBW.P3Correspondence
/- Generated from hptbw_isolap3.nb by verification/p3_notebook.py. -/
noncomputable section
namespace HPTBW.CDT
open Paper Five
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

def savedNum (Alpha c_0 Mu_0 m n Omega_n Omega_1pn Omega_d1pm N_22 N_33 U_22 U_33 : ℝ) : ℝ :=
"""+emit(n)+"""

def savedDen (Alpha c_0 Omega_n Omega_1pn Omega_2pn : ℝ) : ℝ :=
"""+emit(d)+"""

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
"""
    write_generated(Path(__file__).resolve().parents[1]/'HPTBW/Certificates/Cubic/P3Notebook.lean', src)
if __name__=='__main__':
    generate(sys.argv[1])
