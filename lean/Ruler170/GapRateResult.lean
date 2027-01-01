module

public import Ruler170.GapRest

/-! Comparación con el control escalar del segundo momento, sin una hipótesis de pago del hueco. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

def MomentProgram : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k) (price : ℝ),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v price ∧ FixedCosts p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      (Edges fun a ↦ LawBound (atBeta u a) p) ∧ Bill u p price

theorem MomentProgram.direct (f : MomentProgram) : DirectProgram := by
  intro v hv
  obtain ⟨k,p,c,e,g,l,m,j⟩ := f v hv
  refine ⟨k,p,c,e,g.light,l,m,?_⟩
  intro u d z r
  subst v
  exact ⟨Gap.rates d p e g hv.2,j u d z rfl⟩

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.moment_lower (l : AtFive Short.answer) (f : MomentProgram) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.direct_lower l f.direct

theorem erdos170.moment_value (l : AtFive Short.answer) (f : MomentProgram) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.direct_value l f.direct

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print MomentProgram
#check @MomentProgram.direct
#check @erdos170.moment_lower
#check @erdos170.moment_value
#print axioms MomentProgram.direct
#print axioms erdos170.moment_lower
#print axioms erdos170.moment_value
