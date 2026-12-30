module

public import Ruler170.GapGroup
public import Ruler170.ReserveQuarter
public import Ruler170.ReserveSURows
public import Ruler170.ReserveSLRows
public import Ruler170.ReserveTURows
public import Ruler170.ReserveTLRows

/-! Combinaciones de las filas de D que representan las dos medias. -/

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

def centeredS (t : ℝ) :=
  a₀ * (50*(negativeRow 0.01 t - negativeRow (-0.01) t)) + negativeRow 0 t

def centeredT (t : ℝ) := centeredS t + negativeRow 0 t + headPlus 0 t

def commonRow : Track :=
  (timesInt 313300386805046193127561816103851900397836360740003146450 (groupN 100000)).plus
    (timesInt (-313300386805046193127561816103851900397836360740003146450) (groupN (-100000)))

theorem common_eq {t : ℝ} (h : 0 ≤ t) :
    valAt commonRow t = 1e275 * (a₀ * (50*(negativeRow 0.01 t - negativeRow (-0.01) t))) := by
  rw [commonRow,val_plus,val_times,val_times,groupN_eq,groupN_eq,fullN_eq _ h,fullN_eq _ h]
  norm_num [mag,Jets.S,a₀,Curve.coeff]
  ring

theorem SU.base_value {t : ℝ} (h : 0 ≤ t) : valAt SU.base t = 1e275 * centeredS t := by
  change valAt (commonRow.plus (timesInt 10000000000000000000000000000000000000000000000000000000 (groupN 0))) t = _
  rw [val_plus,common_eq h,val_times,groupN_eq,fullN_eq _ h,centeredS]
  norm_num [mag,Jets.S,Curve.coeff]
  ring

theorem TU.base_value {t : ℝ} (h : 0 ≤ t) : valAt TU.base t = 1e275 * centeredT t := by
  change valAt ((commonRow.plus (timesInt 20000000000000000000000000000000000000000000000000000000 (groupN 0))).plus
    (timesInt 10000000000000000000000000000000000000000000000000000000 (groupD 0))) t = _
  rw [val_plus,val_plus,common_eq h,val_times,val_times,groupN_eq,groupD_eq,
    fullN_eq _ h,leadD_eq,centeredT,centeredS]
  norm_num [mag,Jets.S,Curve.coeff]
  ring

theorem SL.base_value {t : ℝ} (h : 0 ≤ t) : valAt SL.base t = -(1e275 * centeredS t) := by
  change valAt (timesInt (-1) SU.base) t = _
  rw [val_times,SU.base_value h]
  norm_num

theorem TL.base_value {t : ℝ} (h : 0 ≤ t) : valAt TL.base t = -(1e275 * centeredT t) := by
  change valAt (timesInt (-1) TU.base) t = _
  rw [val_times,TU.base_value h]
  norm_num

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.SU.base_value
#check @Reserve.TU.base_value
#check @Reserve.SL.base_value
#check @Reserve.TL.base_value
#print axioms Reserve.SU.base_value
#print axioms Reserve.TU.base_value
#print axioms Reserve.SL.base_value
#print axioms Reserve.TL.base_value
