module

public import Ruler170.AffineFront

/-!
# Coefficient measures for the three cluster inequalities

One constant, one linear measure in the principal estimate, and
two more linear measures. The quadratic part was treated separately.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front
variable (u : Front) (k : Tilt)

def U := mean k.K u.W
def Z := mean k.K u.Y
def r := fixed 1 - right u.F (u.U k)
def r₂ := right u.J (u.r k)
def q := u.U k - right u.J (u.U k)
def l := u.r₂ k - u.a • u.q k - u.r k
def w₂ := u.U k - u.q k

def TW := -read (u.q k) (Borel.interval - u.a • (u.H + flip u.H))/2 -
  read (u.U k) u.S / 2
def KKterm := -(u.A^2) * read (u.U k) u.KK / 2

def A₁ := u.β * (read (u.r k) Borel.origin + read (u.q k) u.H -
  read (u.l k) u.P + read (u.Z k) (u.P₀+u.P₁))
def B₂ := u.β^2 * (-form (u.U k) u.π₀ u.π₀ / 2 + read (u.q k) u.P +
  read (u.Z k) u.ρ + u.β * read (u.Z k) u.U₂)
def constant := u.TW k + u.KKterm k + u.β * read (u.r₂ k) u.P + u.A₁ k + u.B₂ k

def response :=
  (-u.w₂ k - right u.P (u.U k)) + (u.a • right u.J (u.Z k) + Borel.both u.H (u.Z k))

def main :=
  density u.b (u.r₂ k + u.β • u.response k) +
  cost u.b k (u.P₁ + u.β • u.ρ)

def ell := cost u.b k u.P₀ - density u.b (u.l k)
def force := cost u.b k u.U₂ + density u.b (right u.J (u.Z k) + Borel.both u.P (u.Z k))

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.main
