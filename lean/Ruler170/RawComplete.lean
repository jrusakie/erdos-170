module

public import Ruler170.RawLowTrial0
public import Ruler170.RawLowTrial1
public import Ruler170.RawLowTrial2
public import Ruler170.RawLowTrial3
public import Ruler170.RawLowTrial4
public import Ruler170.RawHighTrial0
public import Ruler170.RawHighTrial1
public import Ruler170.RawHighTrial2
public import Ruler170.RawHighTrial3
public import Ruler170.RawHighTrial4

/-! Ensayos de precio para las dos referencias sin suavizado. -/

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

open Ruler170.Exact

theorem low_cover : Covers lowSetup 0 (2*knot) :=
  Low0.verified.join (Low1.verified.join (Low2.verified.join (Low3.verified.join Low4.verified)))

theorem high_cover : Covers highSetup 0 (2*knot) :=
  High0.verified.join (High1.verified.join (High2.verified.join (High3.verified.join High4.verified)))

theorem prices : Edges fun a ↦ Raw (basis a) :=
  ⟨result (Gap.basis_ends _) low_pair directions low_cover.trial,
    result (Gap.basis_ends _) high_pair directions high_cover.trial⟩

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.low_cover
#check @RawPrice.high_cover
#check @RawPrice.prices
#print axioms RawPrice.low_cover
#print axioms RawPrice.high_cover
#print axioms RawPrice.prices
