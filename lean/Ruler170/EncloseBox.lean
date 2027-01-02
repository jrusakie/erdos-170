module

public import Ruler170.ExactInitial

/-!
# Integer intervals for the normalized polynomial data

Only the coordinate is scaled. Each Horner step rounds the two
endpoints outwards using Euclidean division, also at negative inputs.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

structure Box where
  l : ℤ
  r : ℤ

def unit : ℤ := 10^12

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

namespace Box

def Holds (b : Box) (x : ℝ) : Prop := (b.l:ℝ) ≤ x ∧ x ≤ (b.r:ℝ)

def mix (b c : Box) : Box :=
  ⟨min (min (b.l*c.l) (b.l*c.r)) (min (b.r*c.l) (b.r*c.r)),
   max (max (b.l*c.l) (b.l*c.r)) (max (b.r*c.l) (b.r*c.r))⟩

def shrink (b : Box) (s : ℤ) := Box.mk (b.l/s) (-(-b.r/s))

def step (b c : Box) (a : ℤ) :=
  let v := (mix b c).shrink unit
  Box.mk (a+v.l) (a+v.r)

theorem product {b c : Box} {x y : ℝ} (h : b.Holds x) (g : c.Holds y) :
    (b.mix c).Holds (x*y) := by
  obtain ⟨a,d⟩ := h
  obtain ⟨e,f⟩ := g
  simp only [Holds,mix,Int.cast_min,Int.cast_max,Int.cast_mul]
  have S (t : ℝ) : min (t*c.l) (t*c.r) ≤ t*y ∧ t*y ≤ max (t*c.l) (t*c.r) := by
    rcases le_total 0 t with l|l
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left e l),
        le_max_of_le_right (mul_le_mul_of_nonneg_left f l)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left f l),
      le_max_of_le_left (mul_le_mul_of_nonpos_left e l)⟩
  rcases le_total 0 y with l|l
  · exact ⟨min_le_of_left_le ((S _).1.trans (mul_le_mul_of_nonneg_right a l)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right d l).trans (S _).2)⟩
  exact ⟨min_le_of_right_le ((S _).1.trans (mul_le_mul_of_nonpos_right d l)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right a l).trans (S _).2)⟩

theorem outward {b : Box} {x : ℝ} (H : b.Holds x) {s : ℤ} (p : 0 < (s:ℝ)) :
    (b.shrink s).Holds (x / s) := by
  have E (z : ℤ) : (((z/s:ℤ):ℝ)) ≤ (z:ℝ)/s := by
    apply (le_div_iff₀ p).mpr
    exact_mod_cast Int.ediv_mul_le z (by exact_mod_cast p.ne')
  change (((b.l/s:ℤ):ℝ)) ≤ x/s ∧ x/s ≤ ((-(-b.r/s):ℤ):ℝ)
  rw [Int.cast_neg]
  refine ⟨(E _).trans (div_le_div_of_nonneg_right H.1 p.le),?_⟩
  have G := E (-b.r)
  rw [Int.cast_neg,neg_div] at G
  exact (div_le_div_of_nonneg_right H.2 p.le).trans (neg_le_neg_iff.mp (by simpa using G))

theorem hop {b c : Box} {x y : ℝ} (H : b.Holds ((unit:ℝ)*x))
    (G : c.Holds y) (a : ℤ) : (b.step c a).Holds (a+x*y) := by
  have V := outward (product H G) unit_pos
  rw [mul_assoc,mul_div_cancel_left₀ _ unit_pos.ne'] at V
  simp only [step,Holds,Int.cast_add,add_le_add_iff_left]
  exact V

end Box

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Box.hop
