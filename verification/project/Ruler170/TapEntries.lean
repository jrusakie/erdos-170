module

public import Ruler170.TapNearest

/-! Entradas enteras de los cinco perfiles exponenciales antes del empaquetado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open IntegerAxes

def xiEntry (r : ℤ) (i : ℕ) := times (lagAmp i) (lagNodes r i)
def minusEntry (r : ℤ) (m : ℕ) := times (minusAmp m) (lineNodes r m)
def plusEntry (r : ℤ) (m : ℕ) := times (plusAmp m) (lineNodes r m)
def thetaEntry (i : ℕ) := nearest (thetaAmp i) scale
def etaEntry (i : ℕ) := nearest (etaAmp i) scale

variable {r : ℤ}

theorem xi_close (v : Vertex r) (d : Cell) :
    |2^34*(plan chosenTable).xi (r/10000) d - xiEntry r d.val| ≤ 0.51 :=
  (lag_amp d).entry (lagScale_le d.val) (lag_cost v d) (v.lag.sample_bound _) (xi_error v d)

theorem minus_close (v : Vertex r) {m : ℕ} (h : m < 2831) :
    |2^34*(plan chosenTable).zMinus (r/10000) m - minusEntry r m| ≤ 0.51 :=
  (minus_amp h).entry (minusScale_le h) (line_cost v h) (v.line.sample_bound _) (minus_error v h)

theorem plus_close (v : Vertex r) {m : ℕ} (h : m < 2831) :
    |2^36*(plan chosenTable).zPlus (r/10000) m - plusEntry r m| ≤ 0.51 :=
  (plus_amp h).entry (plusScale_le m) (line_cost v h) (v.line.sample_bound _) (plus_error v m)

theorem theta_close (i : Cell) : |2^26*rowTheta i - thetaEntry i.val| ≤ 0.51 :=
  (theta_amp i).round

theorem eta_close (i : Cell) : |2^24*rowEta i - etaEntry i.val| ≤ 0.51 :=
  (eta_amp i).round

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.xi_close
#check @Cubic.minus_close
#check @Cubic.plus_close
#check @Cubic.theta_close
#check @Cubic.eta_close
#print axioms Cubic.xi_close
#print axioms Cubic.minus_close
#print axioms Cubic.plus_close
#print axioms Cubic.theta_close
#print axioms Cubic.eta_close
