module

public import Ruler170.RawAxisU

/-! Primer tramo de la segunda dirección, a escala 2²⁹. -/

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

def proxyV : Triple :=
  ⟨[-103110083221,-407634767173,3931696326648,-4632176000000],
   [-85581732669,404578169487,25492963354,-1152259897380,841722000000],
   [480985951768,-935658331090,450524000000]⟩

def V0 : ℤ :=
  68222780728735367549298747350282500347202177835062662374915227765964394400219581172097278020575110562804834751596084856631615254621445053579809556114351920874175219491170122611973324725210826721411350044608264150933337878298624 * 10^278

theorem V0_eq : proxyV.left.partner IntegerAxes.W = V0 := by decide +kernel

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.V0_eq
#print axioms RawPrice.V0_eq
