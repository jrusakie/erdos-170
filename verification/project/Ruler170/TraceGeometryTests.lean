module

public import Ruler170.TraceDistance

/-!
# A single geometric certificate for the reference model

No omitted norm, input function, smoothing measure, or choice of
competing measure appears among the geometric tests.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Plan
variable (A : Plan)

structure Geometry : Prop where
  integers : A.Tests
  directions : Forms.small A.axes
  lines : ∀ a ∈ First, ∀ r ∈ Second, ∃ d : Jet (A.kernel a r), d.Fits 0.00243

structure Precision (c : Recipe) : Prop where
  axes : Nearby c.axes A.axes
  profiles : ∀ r ∈ Second, Errors A c r

theorem data {c : Recipe} (u : c.Regular) (n : Near c.b) (g : A.Geometry)
    (p : A.Precision c) : A.model.Data u A.grid := by
  refine ⟨p.axes,g.directions,Pair.tolerance n.abs,Pair.omitted,?_,Band.certified,
    fun a l r h ↦ ?_⟩
  · exact funext fun i ↦ funext fun j ↦ (pair_cell i j).symm
  obtain ⟨d,k⟩ := g.lines a l r h
  exact ⟨A.shift_eq a,(p.profiles r h).spatial_error n u l,d.omitted k,A.assembled a r⟩

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.data
