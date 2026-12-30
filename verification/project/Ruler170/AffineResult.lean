module

public import Ruler170.AffineDomain

/-!
# From tests on the initial law to the full and widened comparisons

The same profiles serve every shift and every initial law at
their variance. The atomic profile is prescribed at zero.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def Line (B : Source) {k : Tilt} (p : Profiles k) (v : ℝ) :=
  ∀ u : Front, Domain B u → u.V = v → Windows u p B.axes ∧ Certificate u p

structure Program (B : Source) : Prop where
  fixed : B.Ready
  zero : Line B Zero.profiles 0
  families : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
    ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Line B p v

theorem Line.at_profile {B : Source} (t : B.Ready) {k : Tilt} {p : Profiles k} {v : ℝ}
    (l : Line B p v) : Source.At t p Forms.cluster v := by
  intro s hv low _ _ _ d
  obtain ⟨x,y⟩ := l (front s (Source.corners t s)) (domain t s d low) hv
  exact ⟨x.transfer,y.direct d⟩

theorem Program.blocks {B : Source} (h : Program B)
    {f w p : ℝ → ℝ} (t : Stationary.Arc f w p) : WideBlocks := by
  apply Source.blocks h.fixed t
  refine ⟨h.zero.at_profile h.fixed,fun v hv ↦ ?_⟩
  obtain ⟨k,p,x,y⟩ := h.families v hv
  exact ⟨k,p,x,y.at_profile h.fixed⟩

end Ruler170.Affine
#print axioms Ruler170.Affine.Program.blocks
