module

public import Ruler170.ExactFast

/-!
# Normalized coordinates on each interval

The integral of a normalized row is computed before it is expanded.
The proof also covers a closed terminal interval.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Exact

namespace Poly

def translate (p : Poly) (l r : ℚ) : Poly :=
  p.plug Row.scalar (.cons (-(l+r)/(r-l)) (.scalar (2/(r-l))))

theorem translate_val (p : Poly) (l r : ℚ) (x : ℝ) :
    (translate p l r).val x = p.val (2/((r:ℝ)-l) * x + -((l:ℝ)+r)/(r-l)) := by
  let a := -(l+r)/(r-l)
  let b := 2/(r-l)
  have H := Meaning.rational.plug (atPoint x) Row.scalar (scalar_eq x)
    (.cons a (.scalar b)) p
  have E : (atPoint x).read (.cons a (.scalar b)) = (a:ℝ) + x * (b:ℝ) := by
    change Meaning.rational.val (.cons a (.scalar b)) x = _
    rw [Meaning.val_cons,Meaning.val_scalar]
    rfl
  rw [E,add_comm,mul_comm x] at H
  simp only [a,b,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_ofNat] at H
  exact H

theorem translate_integral (p : Poly) {l r : ℚ} (h : l < r) :
    (∫ x in (l:ℝ)..(r:ℝ), (translate p l r).val x) =
      (((r-l)*p.area (-1) 1/2:ℚ):ℝ) := by
  have hi : (l:ℝ) < r := by exact_mod_cast h
  have N : (r:ℝ)-l ≠ 0 := (sub_pos.mpr hi).ne'
  let c : ℝ := 2/((r:ℝ)-l)
  let d : ℝ := -((l:ℝ)+r)/((r:ℝ)-l)
  have L : c*l+d = ((-1:ℚ):ℝ) := by simp only [c,d,Rat.cast_neg,Rat.cast_one]; field_simp; ring
  have R : c*r+d = ((1:ℚ):ℝ) := by simp only [c,d,Rat.cast_one]; field_simp; ring
  have H := intervalIntegral.integral_comp_mul_add (a := (l:ℝ)) (b := (r:ℝ))
    p.val (show c ≠ 0 by exact div_ne_zero (by norm_num) N) d
  rw [L,R,p.integral,smul_eq_mul] at H
  simp_rw [translate_val]
  rw [H]
  simp only [c,inv_div,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  ring

theorem segment_integral (p : Poly) {l r : ℚ} (h : l < r) (closed : Bool) :
    let f := Curve.val (segment l r closed (translate p l r))
    Integrable f ∧ (∫ x, f x) = (((r-l)*p.area (-1) 1/2:ℚ):ℝ) := by
  dsimp only
  rw [← translate_integral p h,intervalIntegral.integral_of_le
    (show (l:ℝ) ≤ r by exact_mod_cast h.le)]
  rw [funext (val_segment h.le closed (translate p l r))]
  have C : Continuous (translate p l r).val := Meaning.rational.continuous _
  have K : IntegrableOn (translate p l r).val (Icc (l:ℝ) (r:ℝ)) :=
    C.continuousOn.integrableOn_Icc
  cases closed
  · simp only [Bool.false_eq_true,ite_false,integrable_indicator_iff measurableSet_Ico,
      integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc]
    exact ⟨K.mono_set Ico_subset_Icc_self,True.intro⟩
  · simp only [ite_true,integrable_indicator_iff measurableSet_Icc,
      integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]
    exact ⟨K,True.intro⟩

end Poly
end Ruler170.Exact
#print axioms Ruler170.Exact.Poly.segment_integral
