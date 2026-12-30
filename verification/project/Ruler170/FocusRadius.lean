module

public import Ruler170.FocusSector

/-! Mínimo entero de una cuadrática en una banda radial.
Los cocientes de enteros se redondean hacia abajo aun con numerador negativo. -/

@[expose] public section
open Real
namespace Ruler170.Focus
def R : ℤ := C

def endpoint (c k t : ℤ) := t*(k*R+c*t)/R^2

def radial (c k l h : ℤ) :=
  if c ≤ 0 then min (endpoint c k l) (endpoint c k h)
  else if 0 ≤ k*R+2*c*l then endpoint c k l
  else if k*R+2*c*h ≤ 0 then endpoint c k h
  else -(k^2)/(4*c)

def disk (v : Vec) (c : ℤ) := -v.sq/(4*c)

structure Zone where
  l : ℤ
  h : ℤ
  p : Vec
  q : Vec

noncomputable section

def Zone.Inside (w : Zone) (z : ℂ) : Prop :=
  (w.l:ℝ) ≤ (R:ℝ)*‖z‖ ∧ (R:ℝ)*‖z‖ ≤ w.h ∧ 0 ≤ w.p.det z ∧ w.q.det z ≤ 0

theorem rpos : (0:ℝ) < R := by rw [R,Int.cast_natCast]; exact cpos

theorem floor_mul (n : ℤ) {d : ℤ} (e : 0 < d) :
    ((n/d:ℤ):ℝ)*d ≤ n := by
  have t := Int.emod_nonneg n e.ne'
  have k := Int.emod_add_mul_ediv n d
  have b : n/d*d ≤ n := by linarith only [t,k]
  exact_mod_cast b

theorem endpoint_lower (c k x : ℤ) :
    (endpoint c k x:ℝ)*(R:ℝ)^2 ≤ (x:ℝ)*((k:ℝ)*R+(c:ℝ)*x) := by
  have e := floor_mul (x*(k*R+c*x)) (by decide : (0:ℤ) < R^2)
  push_cast at e
  exact e

theorem parabola {w n r : ℝ} (a : 0 < w) (t : 4*w*r ≤ -n^2) (x : ℝ) :
    r ≤ n*x + w*x^2 := by
  apply le_of_mul_le_mul_left _ a
  linarith only [t,sq_nonneg (2*w*x+n)]

variable {k c l h : ℤ} {x : ℝ}

theorem radial_le (a : (l:ℝ) ≤ (R:ℝ)*x) (b : (R:ℝ)*x ≤ h) :
    (radial c k l h:ℝ) ≤ (k:ℝ)*x+(c:ℝ)*x^2 := by
  have f := endpoint_lower c k l
  have g := endpoint_lower c k h
  have P := sq_pos_of_pos rpos
  have lo := sub_nonneg.mpr a
  have hi := sub_nonneg.mpr b
  unfold radial
  split
  next hc =>
    have u : (c:ℝ) ≤ 0 := by exact_mod_cast hc
    apply le_of_mul_le_mul_right _ P
    rw [Int.cast_min]
    rcases le_total 0 ((k:ℝ)*R+(c:ℝ)*(R*x+l)) with t|t
    · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) P.le).trans
      linarith only [f,mul_nonneg lo t]
    have v : (k:ℝ)*R+(c:ℝ)*(R*x+h) ≤ 0 := by
      linarith only [t,mul_nonpos_of_nonpos_of_nonneg u (sub_nonneg.mpr (a.trans b))]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) P.le).trans
    linarith only [g,mul_nonpos_of_nonneg_of_nonpos hi v]
  next hc =>
    have u : (0:ℝ) < c := by exact_mod_cast (lt_of_not_ge hc)
    split
    next t =>
      have i : (0:ℝ) ≤ (k:ℝ)*R+2*c*l := by exact_mod_cast t
      have j : (0:ℝ) ≤ (k:ℝ)*R+(c:ℝ)*(R*x+l) := by
        linarith only [i,mul_nonneg u.le lo]
      apply le_of_mul_le_mul_right _ P
      linarith only [f,mul_nonneg lo j]
    split
    next t =>
      have i : (k:ℝ)*R+2*c*h ≤ 0 := by exact_mod_cast t
      have j : (k:ℝ)*R+(c:ℝ)*(R*x+h) ≤ 0 := by
        linarith only [i,mul_nonneg u.le hi]
      apply le_of_mul_le_mul_right _ P
      linarith only [g,mul_nonpos_of_nonneg_of_nonpos hi j]
    apply parabola u
    have d := floor_mul (-(k^2)) (show (0:ℤ)<4*c by omega)
    rw [mul_comm]
    push_cast at d
    exact d

theorem disk_le (v : Vec) (i : 0 < c) (z : ℂ) :
    (disk v c:ℝ) ≤ v.lin z + (c:ℝ)*‖z‖^2 := by
  have a : (0:ℝ) < c := by exact_mod_cast i
  apply le_trans _ (add_le_add_left (abs_le.mp (v.cauchy z)).1 _)
  rw [← neg_mul]
  apply parabola a
  have m := floor_mul (-v.sq) (show (0:ℤ) < 4*c by omega)
  rw [mul_comm,neg_sq,← Vec.sq_point]
  push_cast at m
  exact m

theorem sector_le {w : Zone} {v : Vec} {z : ℂ} (e : w.Inside z)
    (b : Vec.slope w.p w.q v k = true) :
    (radial c k w.l w.h:ℝ) ≤ v.lin z + (c:ℝ)*‖z‖^2 :=
  (radial_le e.1 e.2.1).trans (add_le_add_left (Vec.slope_le b e.2.2.1 e.2.2.2) _)

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms sector_le
#print axioms disk_le
