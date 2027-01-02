module

public import Ruler170.RawDirectionCheck

/-! Primer tramo del eje X. Coeficientes de 3-3-11 trasladados a la coordenada x y redondeados a 10⁻¹². -/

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

def proxyU : Triple :=
  ⟨[1895132981,383990611294,-994574989119,694103000000],
   [-10188979980,508943624446,-1435322664834,1360607077052,-440551000000],
   [32536123974,-96082407327,53579000000]⟩

def U0 : ℤ :=
  121434725729278319104144212216720995483413788124758050296972022406054180535049791879040461522158810500352949786940030577392803845868091652235464532815333985709700218958184671094252324663159393682312297864601241409589629130375168 * 10^278

theorem U0_eq : proxyU.left.partner IntegerAxes.X = U0 := by decide +kernel

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.U0_eq
#print axioms RawPrice.U0_eq
