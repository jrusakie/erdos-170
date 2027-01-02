module

public import Ruler170.ReserveDeltaModel

/-! Desigualdades de grado cuatro sobre las tablas completas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Jets Gap Gap.Curve

def capPair (x : ℝ) := 2.46375*x^2 - 2.7*x^4
def minJoint (x : ℝ) := 1.07631*x^2 - 1.89*x^4

theorem DP.bill {x : ℝ} (h : x ∈ Icc 0 0.11) :
    topPair x - topPair 0 - a₀*capPair x ≤ 2e-30 := by
  have E := DP.gain h
  change valAt (DP.base.plus (slide DP.adjust)) x -
    valAt (DP.base.plus (slide DP.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,DP.base_value h.1,DP.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [DP.adjust,E_eq,horner] at E
  unfold capPair a₀
  linarith only [E]

theorem DJ.bill {x : ℝ} (h : x ∈ Icc 0 0.16) :
    topJoint x - topJoint 0 + 2*a₀*minJoint x ≤ 2e-30 := by
  have E := DJ.gain h
  change valAt (DJ.base.plus (slide DJ.adjust)) x -
    valAt (DJ.base.plus (slide DJ.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,DJ.base_value h.1,DJ.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [DJ.adjust,E_eq,horner] at E
  unfold minJoint a₀
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.DP.bill
#check @Reserve.DJ.bill
#print axioms Reserve.DP.bill
#print axioms Reserve.DJ.bill
