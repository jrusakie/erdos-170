module

public import Ruler170.RawComplete

/-! Retirada de la última comparación estática del precio de la ventana inferior. -/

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
open Reduction Smooth

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Law.Ready k v ∧
    LightProfile p ∧ (Edges fun a ↦ Extra.Near (basis a) p) ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Price.minimum v u.β ≤ u.available k

theorem to_smooth (s : Program) : Smooth.Program := ⟨prices,s⟩

end RawPrice

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.raw_lower (l : AtFive Short.answer) (f : RawPrice.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.smooth_lower l (RawPrice.to_smooth f)

theorem erdos170.raw_value (l : AtFive Short.answer) (f : RawPrice.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.smooth_value l (RawPrice.to_smooth f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print RawPrice.Program
#check @RawPrice.to_smooth
#check @erdos170.raw_lower
#check @erdos170.raw_value
#print axioms RawPrice.to_smooth
#print axioms erdos170.raw_lower
#print axioms erdos170.raw_value
