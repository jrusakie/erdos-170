module

public import Ruler170.LawCertified

/-! Transferencia al valor de las reglas con el coste de la ley ya reducido al núcleo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Reduction

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Ready k v ∧ Extra.Fixed p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Price.minimum v u.β ≤ u.available k

theorem to_shift (s : Program) : Shift.Program := by
  intro v hv
  obtain ⟨k,p,e,m,l,z,f,t⟩ := s v hv
  refine ⟨k,p,e,m,l,f,?_⟩
  intro u d b a
  exact ⟨laws d p e m.light (a.trans_le hv.2) (by rwa [a]),t u d b a⟩

end Law

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.law_lower (l : AtFive Short.answer) (f : Law.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.shift_lower l (Law.to_shift f)

theorem erdos170.law_value (l : AtFive Short.answer) (f : Law.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.shift_value l (Law.to_shift f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Law.Program
#check @Law.to_shift
#check @erdos170.law_lower
#check @erdos170.law_value
#print axioms Law.to_shift
#print axioms erdos170.law_lower
#print axioms erdos170.law_value
