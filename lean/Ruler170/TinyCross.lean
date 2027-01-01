module

public import Ruler170.TinyOverlap

/-! El peso de orden tres controla el producto cruzado en el solapamiento. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def radius (z : ℝ) := max 40 (z^2)
def crossWeight (z x : ℝ) := |x*f x*((z-x)*f (z-x))|

theorem radius_pos (z : ℝ) : 0 < radius z := by unfold radius;positivity

theorem cross_cont (z : ℝ) : Continuous (crossWeight z) := by
  have := f_cont
  unfold crossWeight
  fun_prop

theorem product_weights (x y : ℝ) :
    40*radius (x+y) ≤ (40+x^2)*(40+y^2) := by
  rw [radius,mul_max_of_nonneg _ _ (by norm_num),max_le_iff]
  exact ⟨by linarith only [sq_nonneg x,sq_nonneg y,sq_nonneg (x*y)],
    by linarith only [sq_nonneg (x*y-40)]⟩

theorem cross_point (z x : ℝ) :
    80*radius z * crossWeight z x ≤ highWeight x^2 + highWeight (z-x)^2 := by
  have V := product_weights x (z-x)
  rw [add_sub_cancel] at V
  have e : (40+x^2)*(40+(z-x)^2)*crossWeight z x = |highWeight x| * |highWeight (z-x)| := by
    unfold crossWeight highWeight
    rw [abs_mul,abs_mul (40+x^2),abs_mul (40+(z-x)^2),
      abs_of_pos (show (0:ℝ)<40+x^2 by positivity),
      abs_of_pos (show (0:ℝ)<40+(z-x)^2 by positivity)]
    ring
  have S := sq_nonneg (|highWeight x|-|highWeight (z-x)|)
  rw [sub_sq,sq_abs,sq_abs] at S
  linarith only [S,e,mul_le_mul_of_nonneg_right V (show 0 ≤ crossWeight z x from abs_nonneg _)]

theorem cross_area {z L : ℝ} (v : z ≤ 2*L) :
    radius z * (∫ x in Icc (z-L) L, crossWeight z x) ≤ 40.5 := by
  have G : Continuous highWeight := by have := f_cont; unfold highWeight;fun_prop
  have I : IntegrableOn (fun x ↦ highWeight x ^ 2) (Icc (z-L) L) := high_energy.1.integrableOn
  have J : IntegrableOn (fun x ↦ highWeight (z-x) ^ 2) (Icc (z-L) L) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have S := setIntegral_mono_on ((cross_cont z).integrableOn_Icc.const_mul (80*radius z))
    (I.add J) measurableSet_Icc (fun x _ ↦ cross_point z x)
  change (∫ x in Icc (z-L) L, 80*radius z * crossWeight z x) ≤
    ∫ x in Icc (z-L) L, highWeight x^2 + highWeight (z-x)^2 at S
  rw [integral_const_mul,integral_add I J,flip_area v (fun x ↦ highWeight x^2)] at S
  have H := (integral_mono_measure (Measure.restrict_le_self (s:=Icc (z-L) L))
    (ae_of_all _ fun _ ↦ sq_nonneg _) high_energy.1).trans
    (high_energy.bill (by norm_num : (0:ℝ) ≤ 1617) (by norm_num))
  linarith only [H,S]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.cross_point
#check @Ruler170.FinitePoly.Tiny.cross_area
#print axioms Ruler170.FinitePoly.Tiny.cross_point
#print axioms Ruler170.FinitePoly.Tiny.cross_area
