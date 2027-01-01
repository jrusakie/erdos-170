module

public import Ruler170.AffineEndpoint

/-!
# Reference tests and scalar tests on laws of the initial interval

This input contains no competing measure on the full interval and
no assumption on a residual norm or on the assembled comparison.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

structure Sufficient (B : Source) : Prop where
  fixed : B.Ready
  atom : ∀ u : Front, Domain B u → u.V = 0 →
    Windows u Zero.profiles B.axes ∧ AtZero.Input u
  rows : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
    ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ ∀ u : Front, Domain B u →
      u.V = v → Windows u p B.axes ∧ u.Prices p

theorem Sufficient.program {B : Source} (s : Sufficient B) : Program B := by
  refine ⟨s.fixed,?_,?_⟩
  · intro u d e
    obtain ⟨w,i⟩ := s.atom u d e
    exact ⟨w,(AtZero.prices s.fixed d e i).certify d⟩
  intro v hv
  obtain ⟨k,p,a,h⟩ := s.rows v hv
  refine ⟨k,p,a,fun u d e ↦ ?_⟩
  obtain ⟨w,i⟩ := h u d e
  exact ⟨w,i.certify d⟩

theorem Sufficient.blocks {B : Source} (h : Sufficient B)
    {f w p : ℝ → ℝ} (t : Stationary.Arc f w p) : WideBlocks :=
  h.program.blocks t

end Ruler170.Affine
#print axioms Ruler170.Affine.Sufficient.blocks
