module

public import Ruler170.JetTrack
public import Ruler170.JetHPos
public import Ruler170.JetHNeg
public import Ruler170.JetHEnd

/-!
# The forward residual before translation to each cell
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def cA : ℤ := (A:ℤ)*10^35

def pairTrack (p q : Train) := (Track.start p).times (Track.start q)

def lead : Track :=
  (pairTrack hNeg hPos).plus (Track.start (shift B (scale cA hEnd) ++ [(0,[-(S*S)])]))

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Track.agree
