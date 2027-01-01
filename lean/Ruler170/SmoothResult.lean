module

public import Ruler170.SmoothStatic

/-! Un precio independiente de todos los filtros y tres momentos absolutos de los factores. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Reduction

def Program : Prop :=
  (Edges fun a ↦ Raw (basis a)) ∧
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Law.Ready k v ∧
    LightProfile p ∧ (Edges fun a ↦ Extra.Near (basis a) p) ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Price.minimum v u.β ≤ u.available k

theorem to_law (s : Program) : Law.Program := by
  intro v hv
  obtain ⟨k,p,e,m,l,z,h,f,t⟩ := s.2 v hv
  exact ⟨k,p,e,m,l,z,fixed p e h s.1 f,t⟩

end Smooth

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.smooth_lower (l : AtFive Short.answer) (f : Smooth.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.law_lower l (Smooth.to_law f)

theorem erdos170.smooth_value (l : AtFive Short.answer) (f : Smooth.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.law_value l (Smooth.to_law f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Smooth.Program
#check @Smooth.to_law
#check @erdos170.smooth_lower
#check @erdos170.smooth_value
#print axioms Smooth.to_law
#print axioms erdos170.smooth_lower
#print axioms erdos170.smooth_value
