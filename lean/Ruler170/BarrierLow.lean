module

public import Ruler170.BarrierLowInput

/-! # Exact tests of every junction and both squares for the lower parameter -/

@[expose] public section
namespace Ruler170.Barrier

theorem low_ok : accepted (-4679) lowRows = true := by decide +kernel

end Ruler170.Barrier

#print axioms Ruler170.Barrier.low_ok
