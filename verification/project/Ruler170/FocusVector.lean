module

public import Ruler170.FocusLedger

/-! Proyecciones sin normalizar para las cajas de frecuencias.
Las identidades de plano de 3-1-29 no requieren elegir una fase. -/

@[expose] public section
open Real
namespace Ruler170.Focus

structure Vec where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace Vec

def opp (a : Vec) : Vec := ⟨-a.x,-a.y⟩
def dot (a b : Vec) := a.x*b.x+a.y*b.y
def cross (a b : Vec) := a.x*b.y-a.y*b.x
def sq (a : Vec) := a.dot a

noncomputable section

def point (p : Vec) : ℂ := ⟨p.x,p.y⟩
def lin (p : Vec) (z : ℂ) : ℝ := p.x*z.re+p.y*z.im
def det (p : Vec) (z : ℂ) : ℝ := p.x*z.im-p.y*z.re

variable (p q v : Vec) (z : ℂ)

theorem dot_comm : p.dot q = q.dot p := by unfold dot; ring

theorem opp_det : p.opp.det z = -p.det z := by
  simp only [opp,det,Int.cast_neg]
  ring

theorem opp_lin : p.opp.lin z = -p.lin z := by
  simp only [opp,lin,Int.cast_neg]
  ring

theorem lin_point : v.lin p.point = (p.dot v:ℝ) := by
  simp only [point,dot,lin,Int.cast_add,Int.cast_mul]
  ring

theorem sq_point : (p.sq:ℝ) = ‖p.point‖^2 := by
  simp only [sq,dot,Complex.sq_norm,Complex.normSq_apply,point,Int.cast_add,Int.cast_mul]

theorem identity : (p.sq:ℝ)*v.lin z =
    (p.dot v:ℝ)*p.lin z + (p.cross v:ℝ)*p.det z := by
  unfold sq dot lin cross det
  push_cast
  ring

theorem resolve : ((p.cross q:ℤ):ℂ)*z =
    ((-q.det z:ℝ):ℂ)*p.point+((p.det z:ℝ):ℂ)*q.point := by
  apply Complex.ext <;> simp [cross,det,point,Complex.mul_re,Complex.mul_im] <;> ring

theorem resolve_lin : (p.cross q:ℝ)*v.lin z =
    (-q.det z)*(p.dot v:ℝ)+p.det z*(q.dot v:ℝ) := by
  unfold cross lin dot det
  push_cast
  ring

theorem norm_sq : (p.lin z)^2+(p.det z)^2 = (p.sq:ℝ)*‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold lin det sq dot
  push_cast
  ring

theorem cauchy : |p.lin z| ≤ ‖p.point‖*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← p.sq_point,← p.norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_resolve (a : 0 < p.cross q) (b : 0 ≤ p.det z) (c : q.det z ≤ 0) :
    (p.cross q:ℝ)*‖z‖ ≤ (-q.det z)*‖p.point‖+p.det z*‖q.point‖ := by
  have H := norm_add_le (((-q.det z:ℝ):ℂ)*p.point) (((p.det z:ℝ):ℂ)*q.point)
  rw [← resolve,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr c),abs_of_nonneg b] at H
  have E : ‖((p.cross q:ℤ):ℂ)‖ = (p.cross q:ℝ) := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by exact_mod_cast a : (0:ℝ) < p.cross q)]
  rwa [E] at H

end
end Vec
end Ruler170.Focus
open Ruler170.Focus
#print axioms Vec.norm_resolve
#print axioms Vec.cauchy
