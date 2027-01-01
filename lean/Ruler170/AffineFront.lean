module

public import Ruler170.AffineDebt

/-!
# Inputs that do not contain the tail of a competitor

Only the law of a difference in the initial interval, four scalar
parameters and the fixed reference functions will be used.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

structure Front where
  a : ℝ
  b : ℝ
  h : ℝ → ℝ
  p : ℝ → ℝ
  primal : Stationary.Piece b h
  slope : Stationary.Piece b p
  W : Test
  Y : Test
  A : ℝ
  β : ℝ
  γ : ℝ
  V : ℝ
  law : Measure ℝ
  finite : IsFiniteMeasure law

attribute [instance] Front.finite

def front (s : Setting) (w : Corners s) : Front :=
  ⟨s.a,s.b,s.h,s.p,s.sol.1.piece,s.slope.piece,w.W,w.Y,s.A,s.β,s.γ,s.V,
    Dual.kernel s.μ,inferInstance⟩

namespace Front
variable (u : Front)

def H := signed u.h u.primal.integrable
def P := signed u.p u.slope.integrable
def F := u.a • Borel.origin + u.H
def S := u.a • (u.H + flip u.H) + corr u.H u.H - Borel.interval
def J := lift u.law
def K := corr u.J
def KK := u.K u.J
def m := Stationary.mass u.a u.h

def shape : Test :=
  ⟨u.h + u.β • u.p,Good.add ⟨u.primal.meas,u.primal.bdd⟩
      (Good.smul ⟨u.slope.meas,u.slope.bdd⟩ u.β)⟩

def P₀ := corr u.H u.H - u.K (corr u.H u.H)
def P₁ := u.K u.S + u.A^2 • u.KK
def ρ := u.K (u.H + u.a • u.P) + (corr u.H u.P + corr u.P u.H)
def U₂ := u.K u.P + corr u.P u.P
def π₀ := Borel.origin + u.P

end Front

theorem shape_eq (s : Setting) (w : Corners s) : (front s w).shape = shape s := rfl
theorem law_eq (s : Setting) (w : Corners s) : (front s w).K = s.K := rfl

end Ruler170.Affine
#print axioms Ruler170.Affine.law_eq
