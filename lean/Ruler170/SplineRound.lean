module

public import Ruler170.SplineExp

/-! Redondeo con signo de las dos coordenadas y del resto. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

structure Rate where
  a : ℤ
  b : ℤ
  d : ℤ

namespace Rate

def cx (r : Rate) (X Y : ℤ) := (X*r.a+Y*r.b)/(240000*r.d)
def cy (r : Rate) (X Y : ℤ) := (Y*r.a-X*r.b)/(240000*r.d)

def extra (r : Rate) (X Y : ℤ) :=
  ((|X|+|Y|)*(r.a^2+r.b^2))/(76800000000*r.d^2) + 3

noncomputable section

structure Exact (r : Rate) (c : ℂ) : Prop where
  pos : 0 < r.d
  re : c.re = (r.a:ℝ)/r.d
  im : c.im = (r.b:ℝ)/r.d

theorem floor (A : ℤ) {B : ℤ} (p : 0 < B) :
    (↑(A/B):ℝ) ≤ (A:ℝ)/B ∧ (A:ℝ)/B < (↑(A/B):ℝ)+1 := by
  have b : (0:ℝ) < B := by exact_mod_cast p
  have k := Int.emod_add_mul_ediv A B
  have h := Int.emod_lt_of_pos A p
  have l := Int.emod_nonneg A p.ne'
  rw [le_div_iff₀ b,div_lt_iff₀ b]
  constructor
  · exact_mod_cast (show A/B*B ≤ A by linarith only [k,l])
  exact_mod_cast (show A < (A/B+1)*B by linarith only [k,h])

variable {r : Rate} {c : ℂ}

theorem Exact.coordinates (e : r.Exact c) (X Y : ℤ) (z : ℂ) (h : ‖z‖ ≤ 1) :
    plane X Y (c*z) / 240000 ≤ plane (r.cx X Y) (r.cy X Y) z + 2 := by
  have i : (0:ℝ) < r.d := by exact_mod_cast e.pos
  have bound (A : ℤ) (x : ℝ) (b : x ≤ 1) :
      ((A:ℝ)/(240000*r.d))*x ≤ (↑(A/(240000*r.d)):ℝ)*x + 1 := by
    obtain ⟨l,u⟩ := floor A (show (0:ℤ) < 240000*r.d from mul_pos (by decide) e.pos)
    rw [Int.cast_mul,Int.cast_ofNat] at l u
    have d := mul_le_of_le_one_right (sub_nonneg.mpr l) b
    linarith only [u,d]
  have x := bound (X*r.a+Y*r.b) z.re ((Complex.re_le_norm _).trans h)
  have y := bound (Y*r.a-X*r.b) z.im ((Complex.im_le_norm _).trans h)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul] at x
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul] at y
  have eq : plane X Y (c*z) / 240000 =
      (((X:ℝ)*r.a+Y*r.b)/(240000*r.d))*z.re +
      (((Y:ℝ)*r.a-X*r.b)/(240000*r.d))*z.im := by
    rw [plane,Complex.mul_re,Complex.mul_im,e.re,e.im]
    field_simp
    ring
  rw [eq,plane,cx,cy]
  linear_combination x+y

theorem Exact.rest (e : r.Exact c) (X Y : ℤ) :
    (|(X:ℝ)|+|(Y:ℝ)|)*‖c‖^2 / 76800000000 + 2 ≤ (r.extra X Y:ℝ) := by
  have i : (0:ℝ) < r.d := by exact_mod_cast e.pos
  have j := (floor ((|X|+|Y|)*(r.a^2+r.b^2))
    (show (0:ℤ) < 76800000000*r.d^2 by have := e.pos; positivity)).2
  rw [Int.cast_mul,Int.cast_add,Int.cast_abs,Int.cast_abs,Int.cast_add,Int.cast_pow,
    Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at j
  have eq : ‖c‖^2 = ((r.a:ℝ)^2+r.b^2)/(r.d:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,e.re,e.im]
    ring
  rw [eq,extra,Int.cast_add,Int.cast_ofNat]
  apply le_of_lt
  convert add_lt_add_left j 2 using 1 <;> ring

theorem Exact.upper (e : r.Exact c) (X Y : ℤ) (z : ℂ) (h : ‖z‖ ≤ 1) :
    marked (plane X Y (c*z)) ((|(X:ℝ)|+|(Y:ℝ)|)*‖c‖^2)
      ≤ plane (r.cx X Y) (r.cy X Y) z + (r.extra X Y:ℝ) := by
  unfold marked
  linear_combination e.coordinates X Y z h + e.rest X Y

end
end Rate
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Rate.Exact.upper
#print axioms Rate.floor
#print axioms Rate.Exact.upper
