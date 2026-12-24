import HPTBW.HigherOrder.Coupling.GeneralPaths

/-! Rational functions in E, Z and the collision abscissa X. -/
noncomputable section
namespace HPTBW.General.Leading
open Filter Topology Set Real

def T (v : ℝ) := (1-v)/(1+v)
def Q (x : Params) (i : ℕ) := x.2+i
def H (x : Params) (i : ℕ) := T (x.1.2*x.1.1^i) / T x.1.1
def M (p : ℕ) (x : Params) :=
  ((p:ℝ)^2 + x.2 * H x 0 - Q x p * H x p) / (2*p)
def ell (p : ℕ) (x : Params) (i : ℕ) := 1 - (x.2 + M p x)/Q x i
def data (p : ℕ) (x : Params) : Inputs where
  K n := T (x.1.1^n) / ((n:ℝ)*T x.1.1)
  L i := ell p x i
  D i := H x i / Q x i - (ell p x i)^2

def point (p : ℕ) (a : ℝ) : Params := ((small a,small (a*loc p a)),loc p a)
def base (p : ℕ) : Params := ((0,0),deepX p)
def test (p : ℕ) := {x | x = base p ∨ ∃ a > 0, x = point p a}
def line (p : ℕ) (t : ℝ) : Params := ((T t,0),(p*t-1)^2/(4*t))
def coupling (p : ℕ) (a : ℝ) := force (data p (point p a)) p

theorem T_zero : T 0 = 1 := by norm_num [T]
theorem T_one : T 1 = 0 := by norm_num [T]
theorem T_T {t : ℝ} (ht : 0 < t) : T (T t) = t := by
  have h : 1+T t = 2/(1+t) := by unfold T; field_simp; ring
  rw [T,h,T]
  field_simp
  ring

theorem small_add (x y : ℝ) : small (x+y) = small x*small y := by
  unfold small; rw [mul_add,exp_add]

theorem small_nat (a : ℝ) (i : ℕ) : small (a*i) = small a^i := by
  unfold small; rw [← exp_nat_mul]; congr 1; ring

theorem H_point (p : ℕ) (a : ℝ) (i : ℕ) :
    H (point p a) i = tanh (a*(loc p a+i))/tanh a := by
  rw [tanh_small,tanh_small,mul_add,small_add,small_nat]
  rfl

theorem K_point (p : ℕ) (a : ℝ) (n : ℕ) :
    (data p (point p a)).K n = tanh (a*n)/((n:ℝ)*tanh a) := by
  rw [tanh_small,tanh_small,small_nat]
  rfl

theorem M_point {p : ℕ} (hp : 4 ≤ p) {a : ℝ} (ha : 0 < a) :
    M p (point p a) = wave a (loc p a) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 := zero_lt_one.trans hp'
  obtain ⟨hx,he⟩ := loc_spec hp' ha
  unfold sumWave at he
  have he' : wave a (loc p a+p) = p - wave a (loc p a) := by linarith
  rw [M,H_point,H_point,Nat.cast_zero,add_zero]
  change ((p:ℝ)^2 + loc p a * _ - (loc p a+p) * _) / _ = _
  rw [← mul_div_assoc,← mul_div_assoc,← wave_sq ha hx,
    ← wave_sq ha (add_pos hx hp0),he']
  field_simp
  ring

theorem L_point {p : ℕ} (hp : 4 ≤ p) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (data p (point p a)).L i =
      1 - (loc p a + wave a (loc p a))/(loc p a+i) := by
  simp only [data,ell,M_point hp ha,Q]
  rfl

theorem D_point {p : ℕ} (hp : 4 ≤ p) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (data p (point p a)).D i = tanh (a*(loc p a+i))/(tanh a*(loc p a+i)) -
      (1 - (loc p a + wave a (loc p a))/(loc p a+i))^2 := by
  simp only [data,ell,M_point hp ha,H_point,Q]
  rw [div_div]
  rfl

theorem line_one (p : ℕ) : line p 1 = base p := by simp [line,base,deepX,T_one]

theorem H_line (p : ℕ) {t : ℝ} (ht : 0 < t) (i : ℕ) : H (line p t) i = 1/t := by
  simp only [H,line,zero_mul,T_zero,T_T ht]

theorem M_line {p : ℕ} (hp : 4 ≤ p) {t : ℝ} (ht : 0 < t) :
    M p (line p t) = (p*t-1)/(2*t) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [M,H_line p ht,H_line p ht,Q]
  field_simp
  ring

theorem D_line {p : ℕ} (hp : 4 ≤ p) {t : ℝ} (ht : 0 < t)
    {i : ℕ} (hi : 0 < i) :
    (data p (line p t)).D i = (i:ℝ)*(p-i)/(Q (line p t) i)^2 := by
  change H (line p t) i / Q (line p t) i - (ell p (line p t) i)^2 = _
  rw [H_line p ht,ell,M_line hp ht]
  simp only [Q,line]
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  field_simp
  ring

end HPTBW.General.Leading
