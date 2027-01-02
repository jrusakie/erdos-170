module

public import Ruler170.NearRead

/-! Las tres contribuciones a la segunda diferencia sobre el eje común. -/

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


def linearLoss (u : Front) (t w z x : ℝ) :=
  proxy x * (2*(F u t x+G u t x)-traceAt u t w z x-traceAt u t w (-z) x)

def limitLine (t z : ℝ) := 0.0092 + 29*z^2 + 7.01*|z| + tollEcho t

theorem Data.linear {u : Front} {s : Setup} {t w z : ℝ} (d : Data u s)
    (h : t ∈ Icc u.b 0.30) (q : |z| ≤ 0.055) (n : 0 ≤ w) :
    Paid (linearLoss u t w z) (limitLine t z) := by
  refine (((d.line_pair h q).add (d.gate_pair z)).add (d.echo_pair h.2 q)).mono ?_ le_rfl
  intro x _
  by_cases k : x ∈ Ioo b₀ 1
  · rw [linearLoss,d.on_axis h q n k,d.on_axis h ((abs_neg _).trans_le q) n k,
      sub_neg_eq_add,← sub_eq_add_neg t z,F,G]
    simp only [line]
    exact le_of_eq (by ring)
  simp only [linearLoss,line,proxy_support _ k,zero_mul,sub_zero,add_zero,mul_zero,le_refl]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.linear
#print axioms NearPrice.Data.linear
