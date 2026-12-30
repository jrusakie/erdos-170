module

public import Ruler170.NearDeviation

/-! Transferencia de los dos controles estáticos de potencia. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def maximumCost (t : ℝ) : ℝ := if t < 0.2 then 0.136 else 0.33

theorem err_norm {x y a b q : ℝ} :
    (x+y-q-(a+b-q))^2 ≤ (|x-a|+|y-b|)^2 := by
  rw [sub_sub_sub_cancel_right,add_sub_add_comm,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) _

theorem err_both (x y a b : ℝ) :
    x^2+y^2 ≤ 1.1*(a^2+b^2)+11*(|x-a|+|y-b|)^2 := by
  have E := mul_nonneg (abs_nonneg (x-a)) (abs_nonneg (y-b))
  rw [add_sq (|_|) (|_|),sq_abs,sq_abs]
  linarith only [sq_nonneg (10*x-11*a),sq_nonneg (10*y-11*b),E]

variable {u : Front} {s : Setup} {t : ℝ}

theorem Data.cost (d : Data u s) (h : t ∈ Icc u.b 0.30) :
    Paid (fun x ↦ (F u t x + G u t x - proxy x)^2) (maximumCost t) := by
  have A := d.tables.residual t ⟨d.levels.start.trans h.1,h.2⟩
  have Q : Paid (fun x ↦ density s t x .norm) (tariff t) := paid A.1 A.2
  have V (x : ℝ) := @err_norm (F u t x) (G u t x) (base s t x) (right s t x) (proxy x)
  by_cases k : t < 0.2
  · refine ((Q.scale (by norm_num : (0:ℝ) ≤ 1.004)).add
      ((d.dev h).scale (by norm_num : (0:ℝ) ≤ 251))).mono ?_ ?_
    · intro x _
      rw [density,d.axis,deviation]
      linarith only [V x,sq_nonneg (250*(F u t x+G u t x-proxy x) -
        251*(base s t x+right s t x-proxy x))]
    simp only [tariff,k,maximumCost,allowanceSq,ite_true]
    norm_num
  refine ((Q.scale (by norm_num : (0:ℝ) ≤ 1.1)).add
    ((d.dev h).scale (by norm_num : (0:ℝ) ≤ 11))).mono ?_ ?_
  · intro x _
    rw [density,d.axis,deviation]
    linarith only [V x,sq_nonneg (10*(F u t x+G u t x-proxy x) -
      11*(base s t x+right s t x-proxy x))]
  simp only [tariff,k,maximumCost,allowanceSq,ite_false]
  norm_num

theorem Data.parts (d : Data u s) (h : t ∈ Icc u.b 0.30) :
    Paid (fun x ↦ (F u t x)^2 + (G u t x)^2) 2 := by
  have A := d.tables.parts t ⟨d.levels.start.trans h.1,h.2⟩
  have Q : Paid (fun x ↦ density s t x .both) 1.8 := paid A.1 A.2
  refine ((Q.scale (by norm_num : (0:ℝ) ≤ 1.1)).add
    ((d.dev h).scale (by norm_num : (0:ℝ) ≤ 11))).mono (fun x _ ↦ err_both ..) ?_
  unfold allowanceSq
  split <;> norm_num

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.cost
#check @NearPrice.Data.parts
#print axioms NearPrice.Data.cost
#print axioms NearPrice.Data.parts
