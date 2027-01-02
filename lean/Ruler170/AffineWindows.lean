module

public import Ruler170.AffineDirect

/-!
# The two scalar tests written only in terms of the front data

Use half-open windows at the two jumps and the exact positions of
the suprema in the gap and excess integrals.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front
variable (u : Front) (k : Tilt)

def adjusted := u.W - u.β • u.Y
def rise (t : ℝ) := Branches.window (Ico u.b (u.b+t)) measurableSet_Ico
def first (t : ℝ) :=
  mean u.law u.adjusted - shift t u.adjusted - u.adjusted.val u.b • u.rise t
def second (t : ℝ) :=
  shift (-t) u.shape - mean u.law u.shape + u.shape.val 1 • backTest t
def third (t : ℝ) := fixed (1/u.m) - mirrorAt t u.W + u.β • (shift t u.Y + mirrorAt t u.Y)
def fourth (t : ℝ) := shift (-t) u.shape + mirrorAt t u.shape

def panel : Test := ⟨mask u.b,mask_good _⟩
def low := mean k.H (acting u.b u.shape)
def upper := mean k.H ((1/u.A) • u.panel - acting u.b u.shape)
def loss := u.low k - u.β • u.Z k
def ref := u.H+u.β • u.P

def before (t : ℝ) :=
  let v := right u.P (u.U k)
  (u.r k).val t - (u.r k).val 0 - (u.β-u.γ)*(u.U k).val t +
    u.A*(u.q k).val t - u.β*(v.val t-v.val 0) - read (u.q k) u.ref +
    u.β*((Borel.slice u.ref (u.Z k)).val t - read (u.Z k) (u.K u.ref)) +
    u.A*u.β*(mean u.law (u.Z k)).val t

def gapValue (t : ℝ) :=
  u.before k t - u.adjusted.val u.b * read (mean k.K (u.rise t)) u.ref -
    u.shape.val 1 * dot (u.upper k).val (backTest t).val -
    u.A * (mean u.law (u.low k)).val t -
    u.γ * (ceiling (u.loss k) (Ioc 0 t) + (u.U k).val t)

def after (t : ℝ) :=
  (u.r k).val t + u.a * (u.U k).val t -
    u.β * ((right u.P (u.U k)).val t - (Borel.both u.H (u.Z k)).val t) +
    u.β^2 * (Borel.both u.P (u.Z k)).val t

def excessValue (δ t : ℝ) :=
  u.after k t -
    u.γ * (ceiling (u.loss k) (Ioo (t-u.b) t) + ceiling (u.U k) (Ioo (t-u.b) t)) -
    0.00059053/2 * ceiling (u.U k) (Icc 0 1) -
    0.00024125 * ceiling (u.loss k) (Icc (u.b-2*δ) 1)

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.gapValue
