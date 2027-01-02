module

public import Ruler170.ReserveTariff
import all Ruler170.DriftTransport

/-! Reducción a la localización y la existencia de filtros independientes de la medida. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Reduction Smooth Extra

def Filters : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    Budget k v ∧ p.Even ∧ LossCap p v (0.1*v) ∧ Law.Ready k v ∧
    LightProfile p ∧ NearPrice.LightPair p

theorem of_filters (f : Filters) : Program := by
  intro v hv
  obtain ⟨k,p,b,j,l,w,s,e⟩ := f v hv
  refine ⟨k,p,j,b.scaled hv.1.le hv.2,l,w,s,e,?_⟩
  intro u d _ h
  subst v
  exact tariff_proved d hv.2 b

end Reserve

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.filter_lower (l : AtFive Short.answer) (f : Reserve.Filters) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l (Reserve.exclusion (Reserve.of_filters f))

theorem erdos170.filter_value (l : AtFive Short.answer) (f : Reserve.Filters) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l (Reserve.exclusion (Reserve.of_filters f))

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Reserve.Filters
#print Reserve.Budget
#check @Reserve.tariff_proved
#print axioms Reserve.tariff_proved
#check @Reserve.of_filters
#check @erdos170.filter_lower
#check @erdos170.filter_value
#print axioms Reserve.of_filters
#print axioms erdos170.filter_lower
#print axioms erdos170.filter_value
