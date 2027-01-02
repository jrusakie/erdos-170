module

public import Ruler170.TapPacket

/-! Primer tramo de la antidiagonal creciente del vértice inferior. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def rise768 : ℕ := 0x8314ab570626a7f20c47f28c18852aa830f4e0d061bed9e0c327e6c185a4368309f14b061134620c1d0c84182f60d8304951f06067c5a0c079d1c1804836

theorem rise768_ok : Chunk (2^30) (minusEntry (-48)) 768 16 rise768 :=
  checked (by decide +kernel)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.rise768_ok
#print axioms Cubic.rise768_ok
