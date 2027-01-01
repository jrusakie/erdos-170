module

public import Ruler170.FilterPanel

/-! Comprobación de la altura y del contacto en la variable x del solapamiento. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def lift2 (p : List ℤ) := insert (C 2*X) p

theorem rep_lift2 (x : ℝ) (p : List ℤ) : Rep x (lift2 p) (eval p (2*x)) := by
  simpa only [Int.cast_ofNat,lift2] using insert_rep ((rep_C x 2).times (rep_X x)) p

def lag : Code := C 2-C 2*X

theorem rep_lag (x : ℝ) : Rep x lag (2-2*x) := by
  simpa only [lag,Int.cast_ofNat] using (rep_C x 2).minus ((rep_C x 2).times (rep_X x))

namespace Panel
variable (p : Panel)

def K (x : ℝ) := overlap p.F 0 x

def diagonal (c e : ℤ) : Code :=
  C 2000*(lift2 p.a0-C (value 2 p.a0)) +
    C p.scale*(C c*(lag*lag)+C (2*e)*lag)

def Contact (c e m : ℤ) :=
  p.K 1 ≤ (m:ℝ)/10000 ∧ ∀ x ∈ Icc (0:ℝ) 1,
    p.K 1-p.K x ≤ (c:ℝ)/2000*(2-2*x)^2 + (e:ℝ)/1000*(2-2*x)

theorem read_K (s : p.Sound) (x : ℝ) :
    Rep x (lift2 p.a0) ((p.scale:ℝ)*p.K x) := by
  rw [K,← s.zero]
  exact rep_lift2 _ _

theorem at_two (s : p.Sound) : (value 2 p.a0:ℝ) = p.scale*p.K 1 := by
  simpa only [K,value_cast,Int.cast_ofNat,mul_one] using
    (value_cast 2 p.a0).trans (by simpa only [Int.cast_ofNat,mul_one] using s.zero 1)

theorem contact_ok (s : p.Sound) {c e m : ℤ} {d : Duo}
    (j : decide (10000*value 2 p.a0 ≤ m*p.scale) = true)
    (t : d.test (p.diagonal c e) (C 1-X) = true) : p.Contact c e m := by
  have P := s.pos
  constructor
  · have H : 10000*(value 2 p.a0:ℝ) ≤ m*(p.scale:ℝ) := by exact_mod_cast of_decide_eq_true j
    rw [p.at_two s] at H
    apply le_of_mul_le_mul_left _ P
    linarith only [H]
  intro x hx
  have U := rep_lag x
  have V := ((rep_C x 2000).times ((p.read_K s x).minus (rep_C x (value 2 p.a0)))).plus
    ((rep_C x p.scale).times (((rep_C x c).times (U.times U)).plus ((rep_C x (2*e)).times U)))
  have F := d.ok t hx V ((rep_C x 1).minus (rep_X x))
    (by rw [Int.cast_one];exact sub_nonneg.mpr hx.2)
  rw [p.at_two s,Int.cast_ofNat,Int.cast_mul,Int.cast_ofNat] at F
  apply le_of_mul_le_mul_left _ P
  linarith only [F]

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.contact_ok
#print axioms Ruler170.FinitePoly.Panel.contact_ok
