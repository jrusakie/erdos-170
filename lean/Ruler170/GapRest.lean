module

public import Ruler170.GapTwoPrices

/-! El precio de todo el hueco sólo exige las condiciones escalares del filtro. -/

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

open Stationary Stationary.Solution Enclose

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem crossing_budget {k : Tilt} (m : Scaled k u.V) (h : u.V ≤ 0.00001622)
    {t : ℝ} (ht : t ∈ Ioo (0.05:ℝ) u.b) :
    crossing u k t + supPay u k t ≤ room (u.b-t) := by
  obtain ⟨a,c,g⟩ := provision (show u.b-t ∈ Icc (0:ℝ) 0.1102 from
    ⟨sub_nonneg.mpr ht.2.le,by linarith only [ht.1,(begin_bound d).2]⟩)
  have f : a+c*(2*u.V+moment k) ≤ a+c*0.00023944 :=
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [m.1,h]) g.slope) _
  have j : a+c*moment k ≤ a+c*0.00023944 :=
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [m.1]) g.slope) _
  have l := (price_cross d ht g k).trans
    (mul_le_mul_of_nonneg_left f (le_trans (by norm_num) d.A.1))
  have r := (price_top d ht g k).trans (mul_le_mul_of_nonneg_left j d.gap.1)
  apply (add_le_add l r).trans
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right d.total
    (add_nonneg g.offset (mul_nonneg g.slope (by norm_num)))).trans g.fits

theorem rest {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V)
    (h : u.V ≤ 0.00001622) : Rest u k :=
  fun _ ht ↦ long_pay d p v m h ht (crossing_budget d m h ht)

theorem rates {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V)
    (h : u.V ≤ 0.00001622) : Rates u k :=
  three.rates d p v m h (rest d p v m h)

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.crossing_budget
#check @Gap.rest
#check @Gap.rates
#print axioms Gap.crossing_budget
#print axioms Gap.rest
#print axioms Gap.rates
