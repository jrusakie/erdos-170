module

public import Ruler170.TraceSource

/-!
# Connecting the geometric certificate to the three estimates
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Source
variable {B : Source} (u : B.Ready) {k : Tilt} (p : Profiles k)

def node (u : B.Ready) (p : Profiles k) (s : Setting) (d : Localization.Data s.a s.b s.μ) : Point :=
  ⟨B.plan.grid,B.axes,k,p,s,d,corners u s⟩

def At (u : B.Ready) (p : Profiles k) (test : Point → Prop) (v : ℝ) :=
  ∀ s : Setting, s.V = v → 0.62660077360 ≤ s.a → s.a ≤ 0.62660077362 →
    0.16 ≤ s.b → s.b ≤ 0.1601971606 →
    ∀ d : Localization.Data s.a s.b s.μ, p.Checks (corners u s) B.axes ∧ test (node u p s d)

def Covers (u : B.Ready) (test : Point → Prop) :=
  At u Zero.profiles test 0 ∧
  ∀ v ∈ Ioc (0:ℝ) 0.0000163, ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ At u p test v

theorem operators {h v f : ℝ → ℝ} (t : Stationary.Arc h v f) (z : ℝ) (e : p.Even)
    (a : At u p cluster z) : Shares.Range ByOperators B.plan.grid B.axes B.W B.Y p z := by
  intro s H l r b q d
  obtain ⟨m,n⟩ := a s H l r b q d
  have E := u.model s.a s.b s.h s.w s.p s.sol s.slope
  exact ⟨corners u s,rfl,rfl,E.extend,E.order,m,e,E.residual,n,B.plan.model,data u s t⟩

theorem blocks {h v f : ℝ → ℝ} (t : Stationary.Arc h v f) (g : Covers u cluster) :
    WideBlocks := by
  apply wide
  apply by_operators t
  refine ⟨B.plan.grid,B.axes,B.W,B.Y,B.plan.valid u.geometry.integers,
    operators u _ t 0 Zero.admissible.1 g.1,fun z hz ↦ ?_⟩
  obtain ⟨k,p,x,y⟩ := g.2 z hz
  exact ⟨k,p,x,operators u p t z x.1 y⟩

end Source
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Source.blocks
