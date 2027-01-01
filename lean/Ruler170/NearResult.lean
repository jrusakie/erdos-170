module

public import Ruler170.NearTransform

/-! Eliminación del control del exceso cercano mediante dos momentos absolutos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Reduction Smooth

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Law.Ready k v ∧
    LightProfile p ∧ LightPair p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Price.minimum v u.β ≤ u.available k

theorem to_raw (s : Program) : RawPrice.Program := by
  intro v h
  obtain ⟨k,p,j,r,c,a,b,d,e⟩ := s v h
  exact ⟨k,p,j,r,c,a,b,⟨data_low.near p j d,data_high.near p j d⟩,e⟩

end NearPrice

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.near_lower (l : AtFive Short.answer) (f : NearPrice.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.raw_lower l (NearPrice.to_raw f)

theorem erdos170.near_value (l : AtFive Short.answer) (f : NearPrice.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.raw_value l (NearPrice.to_raw f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print NearPrice.Program
#check @NearPrice.to_raw
#check @erdos170.near_lower
#check @erdos170.near_value
#print axioms NearPrice.to_raw
#print axioms erdos170.near_lower
#print axioms erdos170.near_value
