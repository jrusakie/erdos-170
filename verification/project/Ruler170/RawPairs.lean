module

public import Ruler170.RawLowOFront
public import Ruler170.RawLowOBack
public import Ruler170.RawLowIFront
public import Ruler170.RawHighOFront
public import Ruler170.RawHighOBack
public import Ruler170.RawHighIFront

/-! Los dos perfiles de referencia, cuantificados en ventanas completas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

theorem low_pair : Pair (basis (-0.004679)) LowO.profile.val LowI.profile.val := by
  rw [show (-0.004679:ℝ) = Gap.Curve.coeff (-46790) by norm_num [Gap.Curve.coeff]]
  exact pair_of_tables (by norm_num [Gap.Curve.coeff])
    ⟨rfl,LowO.one,LowO.safe,LowO.Height.certified,LowO.Front.certified,LowO.Back.certified⟩
    ⟨rfl,LowI.one,LowI.safe,LowI.Height.certified,LowI.Front.certified⟩

theorem high_pair : Pair (basis (0.006212)) HighO.profile.val HighI.profile.val := by
  rw [show (0.006212:ℝ) = Gap.Curve.coeff (62120) by norm_num [Gap.Curve.coeff]]
  exact pair_of_tables (by norm_num [Gap.Curve.coeff])
    ⟨rfl,HighO.one,HighO.safe,HighO.Height.certified,HighO.Front.certified,HighO.Back.certified⟩
    ⟨rfl,HighI.one,HighI.safe,HighI.Height.certified,HighI.Front.certified⟩

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.low_pair
#check @RawPrice.high_pair
#print axioms RawPrice.low_pair
#print axioms RawPrice.high_pair
