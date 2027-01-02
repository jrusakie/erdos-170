module

public import Ruler170.ReserveCenterModel

/-! Dos cotas de crecimiento para cada combinación lineal centrada. -/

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

theorem SU.gain {x : ℝ} (h : x ∈ Icc 0 0.11) :
    valAt SU.row x - valAt SU.row 0 ≤ 2e260 := by
  have E : edge SU.stopAt = 0.11 := by norm_num [edge,SU.stopAt,B]
  exact growth (m := SU.height) (n := SU.stopAt) (g := SU.midPulse)
    (d := SU.finalPulse) (u := SU.front) (w := SU.back)
    (by rw [E]; norm_num) SU.arithmetic SU.initial SU.rest SU.small SU.last
    SU.first rfl (by decide +kernel) (by rwa [E])

theorem SU.bill {x : ℝ} (h : x ∈ Icc 0 0.11) :
    centeredS x - centeredS 0 ≤ 22.58*x^2 + 2e-15 := by
  have E := SU.gain h
  change valAt (SU.base.plus (slide SU.adjust)) x -
    valAt (SU.base.plus (slide SU.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,SU.base_value h.1,SU.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [SU.adjust,E_eq,horner] at E
  linarith only [E]

theorem SL.gain {x : ℝ} (h : x ∈ Icc 0 0.11) :
    valAt SL.row x - valAt SL.row 0 ≤ 2e260 := by
  have E : edge SL.stopAt = 0.11 := by norm_num [edge,SL.stopAt,B]
  exact growth (m := SL.height) (n := SL.stopAt) (g := SL.midPulse)
    (d := SL.finalPulse) (u := SL.front) (w := SL.back)
    (by rw [E]; norm_num) SL.arithmetic SL.initial SL.rest SL.small SL.last
    SL.first rfl (by decide +kernel) (by rwa [E])

theorem SL.bill {x : ℝ} (h : x ∈ Icc 0 0.11) :
    22.5*x^2 - 40*x^4 - 2e-15 ≤ centeredS x - centeredS 0 := by
  have E := SL.gain h
  change valAt (SL.base.plus (slide SL.adjust)) x -
    valAt (SL.base.plus (slide SL.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,SL.base_value h.1,SL.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [SL.adjust,E_eq,horner] at E
  linarith only [E]

theorem TU.gain {x : ℝ} (h : x ∈ Icc 0 0.16) :
    valAt TU.row x - valAt TU.row 0 ≤ 2e260 := by
  have E : edge TU.stopAt = 0.16 := by norm_num [edge,TU.stopAt,B]
  exact growth (m := TU.height) (n := TU.stopAt) (g := TU.midPulse)
    (d := TU.finalPulse) (u := TU.front) (w := TU.back)
    (by rw [E]; norm_num) TU.arithmetic TU.initial TU.rest TU.small TU.last
    TU.first rfl (by decide +kernel) (by rwa [E])

theorem TU.bill {x : ℝ} (h : x ∈ Icc 0 0.16) :
    centeredT x - centeredT 0 ≤ 14.51*x^2 + 2e-15 := by
  have E := TU.gain h
  change valAt (TU.base.plus (slide TU.adjust)) x -
    valAt (TU.base.plus (slide TU.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,TU.base_value h.1,TU.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [TU.adjust,E_eq,horner] at E
  linarith only [E]

theorem TL.gain {x : ℝ} (h : x ∈ Icc 0 0.16) :
    valAt TL.row x - valAt TL.row 0 ≤ 2e260 := by
  have E : edge TL.stopAt = 0.16 := by norm_num [edge,TL.stopAt,B]
  exact growth (m := TL.height) (n := TL.stopAt) (g := TL.midPulse)
    (d := TL.finalPulse) (u := TL.front) (w := TL.back)
    (by rw [E]; norm_num) TL.arithmetic TL.initial TL.rest TL.small TL.last
    TL.first rfl (by decide +kernel) (by rwa [E])

theorem TL.bill {x : ℝ} (h : x ∈ Icc 0 0.16) :
    14.4*x^2 - 32*x^4 - 2e-15 ≤ centeredT x - centeredT 0 := by
  have E := TL.gain h
  change valAt (TL.base.plus (slide TL.adjust)) x -
    valAt (TL.base.plus (slide TL.adjust)) 0 ≤ _ at E
  rw [val_plus,val_plus,TL.base_value h.1,TL.base_value le_rfl,slide_eq _ h.1,slide_eq _ le_rfl] at E
  norm_num [TL.adjust,E_eq,horner] at E
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.SU.bill
#check @Reserve.SL.bill
#check @Reserve.TU.bill
#check @Reserve.TL.bill
#print axioms Reserve.SU.bill
#print axioms Reserve.SL.bill
#print axioms Reserve.TU.bill
#print axioms Reserve.TL.bill
