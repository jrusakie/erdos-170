module

public import Ruler170.GapCrossCost

/-! Margen de la tarifa a menos de 0,05, con un error aditivo de cinco millonésimas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

/-- La reserva de aproximación queda separada de las pérdidas por las dos leyes. -/
def floor (t v m a c : ℝ) :=
  3.3*t^2 - 0.0007*t - 0.000005 - (10*v + 0.0033*√(2*v)) -
    (25*t+0.07)/2*m - 0.029*t - 0.15*m*(a+c*v)

def lower (t v m a c d : ℝ) :=
  3.3*t^2 - 0.0007*t - 0.000005 - d -
    (25*t+0.07)/2*m - 0.029*t - 0.15*m*(a+c*v)

def Scaled (k : Tilt) (v : ℝ) : Prop :=
  moment k ≤ 0.000207 ∧ (v < Assembly.cut 358 → moment k ≤ 0.00002)

theorem scaled_of_ratio {k : Tilt} {v : ℝ} (h : v ≤ 0.00001622)
    (r : moment k ≤ 12.74*v) : Scaled k v := by
  constructor
  · linarith only [r,h]
  intro e
  unfold Assembly.cut at e
  linarith only [r,e]

theorem Scaled.light {k : Tilt} {v : ℝ} (h : Scaled k v) : Light k :=
  h.1.trans (by norm_num)

theorem lower_le {t v w m n a c d : ℝ} (ht : 0 ≤ t) (m0 : 0 ≤ m)
    (m1 : m ≤ n) (v0 : 0 ≤ v) (v1 : v ≤ w) (a0 : 0 ≤ a) (c0 : 0 ≤ c)
    (h : 10*v + 0.0033*√(2*v) ≤ d) :
    lower t w n a c d ≤ floor t v m a c := by
  have b := mul_le_mul m1
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v1 c0) : a+c*v ≤ a+c*w)
    (by positivity) (m0.trans m1)
  unfold lower floor
  linarith only [h,b,mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 25*t+0.07)]

def small (t : ℝ) := lower t 0.0000000225 0.00002 0 91000 0.000001
def large (t a c : ℝ) := lower t 0.00001622 0.000207 a c 0.0001811

theorem small_le {k : Tilt} {t v : ℝ} (ht : 0 ≤ t) (g : Scaled k v)
    (l : 0 ≤ v) (h : v < Assembly.cut 358) : small t ≤ floor t v (moment k) 0 91000 := by
  have b : v ≤ 0.0000000225 := h.le.trans (by norm_num [Assembly.cut])
  refine lower_le ht (moment_nonneg k) (g.2 h) l b le_rfl (by norm_num) ?_
  have e : √(2*v) ≤ 0.000213 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [b]⟩
  linarith only [e,b]

theorem large_le {k : Tilt} {t v a c : ℝ} (ht : 0 ≤ t) (g : Scaled k v)
    (l : 0 ≤ v) (h : v ≤ 0.00001622) (q : CrossCap t a c) :
    large t a c ≤ floor t v (moment k) a c := by
  refine lower_le ht (moment_nonneg k) g.1 l h q.left q.right ?_
  have e : √(2*v) ≤ 0.0057 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [h]⟩
  linarith only [e,h]

theorem low_fee {t : ℝ} (x : 0 ≤ t) :
    0.004416*(0.1475+6*t)^2 ≤ small t + 0.00021847 := by
  unfold small lower
  linarith only [x,sq_nonneg (t-0.00602)]

theorem high_fee {t : ℝ} (x : 0 ≤ t) :
    0.004416*(0.1475+6*t)^2 ≤ large t 0 52000 + 0.00044696 := by
  unfold large lower
  linarith only [x,sq_nonneg (t-0.0064)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.scaled_of_ratio
#check @Gap.small_le
#check @Gap.large_le
#check @Gap.low_fee
#check @Gap.high_fee
#print axioms Gap.scaled_of_ratio
#print axioms Gap.small_le
#print axioms Gap.large_le
#print axioms Gap.low_fee
#print axioms Gap.high_fee
