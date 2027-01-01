module

public import Ruler170.ShiftCharge

/-! Comparación con las tres cargas retiradas de las familias positivas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Shift
open Reduction

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Extra.Fixed p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      (Edges fun a ↦ LawBound (atBeta u a) p) ∧
      Price.minimum v u.β ≤ u.available k

theorem to_extra (s : Program) : Extra.Program := by
  intro v hv
  obtain ⟨k,p,e,m,l,z,t⟩ := s v hv
  refine ⟨k,p,e,m,l,z,?_⟩
  intro u d b a
  obtain ⟨w,h⟩ := t u d b a
  refine ⟨w,?_,h⟩
  rw [← a]
  exact ell d (a.trans_le hv.2) p e m.light

end Shift

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.shift_lower (l : AtFive Short.answer) (f : Shift.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.extra_lower l (Shift.to_extra f)

theorem erdos170.shift_value (l : AtFive Short.answer) (f : Shift.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.extra_value l (Shift.to_extra f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Shift.Program
#check @Shift.to_extra
#check @erdos170.shift_lower
#check @erdos170.shift_value
#print axioms Shift.to_extra
#print axioms erdos170.shift_lower
#print axioms erdos170.shift_value
