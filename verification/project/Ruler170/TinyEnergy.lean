module

public import Ruler170.TinyNorm

/-! Tres normas, valores en 0 y anulación en 1 verificados con coeficientes enteros. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

theorem energy :
    (∫ t in (0:ℝ)..1, (225/16 * Q 0 t - Q 2 t)^2) ≤ 124 := by
  have H := energy_of (p:=add (mul 225 (terms 0)) (mul (-16) (terms 2))) (d:=160000)
    (k:=124) (by decide +kernel) (f:=fun t ↦ 225/16 * Q 0 t - Q 2 t)
    (by intro t; rw [eval_add,eval_mul,eval_mul];unfold Q;push_cast;ring)
  exact_mod_cast H

theorem energy3 :
    (∫ t in (0:ℝ)..1, (40 * Q 1 t - Q 3 t)^2) ≤ 5076 := by
  have H := energy_of (p:=add (mul 40 (terms 1)) (mul (-1) (terms 3))) (d:=10000)
    (k:=5076) (by decide +kernel) (f:=fun t ↦ 40 * Q 1 t - Q 3 t)
    (by intro t; rw [eval_add,eval_mul,eval_mul];unfold Q;push_cast;ring)
  exact_mod_cast H

theorem third_norm :
    (∫ t in (0:ℝ)..1, (Q 3 t)^2) ≤ 1961 := by
  have H := energy_of (p:=terms 3) (d:=10000)
    (k:=1961) (by decide +kernel) (f:=Q 3)
    (by intro t;unfold Q;push_cast;ring)
  exact_mod_cast H

theorem Q_zero (j : ℕ) :
    Q j 0 = (FinitePoly.value 0 (terms j):ℝ)/10000 := by
  rw [value_cast,Int.cast_zero];rfl

theorem Q_head : Q 0 0 = 1 ∧ Q 1 0 = 0 ∧ Q 2 0 = -231/40 := by
  have H : FinitePoly.value 0 (terms 0) = 10000 ∧ FinitePoly.value 0 (terms 1) = 0 ∧
      FinitePoly.value 0 (terms 2) = -57750 := by decide +kernel
  rw [Q_zero,Q_zero,Q_zero,H.1,H.2.1,H.2.2]
  norm_num

theorem Q_end {j : ℕ} (h : j ≤ 3) : Q j 1 = 0 := by
  have H : FinitePoly.value 1 (terms j) = 0 := by interval_cases j <;> decide +kernel
  have M := value_cast 1 (terms j)
  rw [H,Int.cast_zero,Int.cast_one] at M
  rw [Q,← M,zero_div]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.energy
#check @Ruler170.FinitePoly.Tiny.energy3
#check @Ruler170.FinitePoly.Tiny.third_norm
#check @Ruler170.FinitePoly.Tiny.Q_head
#check @Ruler170.FinitePoly.Tiny.Q_end
#print axioms Ruler170.FinitePoly.Tiny.energy
#print axioms Ruler170.FinitePoly.Tiny.energy3
#print axioms Ruler170.FinitePoly.Tiny.third_norm
#print axioms Ruler170.FinitePoly.Tiny.Q_head
#print axioms Ruler170.FinitePoly.Tiny.Q_end
