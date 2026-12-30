module

public import Ruler170.ShareOverflow

/-!
# Two scalar tests free of the residual

The coefficients below are functions of the reference profiles,
the parameters of the cluster and the two smoothing laws. They do
not require the unknown residual or the locations of excess atoms.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable (s : Setting) (W Y : Test) (t : ℝ)

def psi :=
  let Z := s.H + s.β • s.P
  let r := fixed 1 - right s.F W
  let q := W - mean (kernel s.μ) W
  let v := right s.P W
  r.val t - r.val 0 - (s.β-s.γ)*W.val t + s.A*q.val t - s.β*(v.val t-v.val 0) -
    read q Z + s.β*((slice Z Y).val t - read Y (s.K Z)) + s.A*s.β*(mean (kernel s.μ) Y).val t

def first :=
  (fixed 1 - right s.F W).val t + s.a * W.val t -
    s.β * ((right s.P W).val t - (both s.H Y).val t) + s.β^2 * (both s.P Y).val t

variable {s : Setting} (w : Corners s) (k : Tilt)

def gapScalar :=
  psi s (mean k.K w.W) (mean k.K w.Y) t -
    frontCost k t w - backCost s k t - s.A * (mean (kernel s.μ) (lowerPhi s k)).val t -
    s.γ * gapLoss w k t

namespace Profiles
variable {k : Tilt} (p : Profiles k)

def excessScalar :=
  Shares.first s (mean k.K w.W) (mean k.K w.Y) t -
    s.γ * mixedLoss w k t - 0.00059053/2 * globalLoss w k - 0.00024125 * p.lastLoss w

def gapFamily : Family := ⟨fun x ↦ gapScalar x w k,
    fun x ↦ p.contour s (cutLeft x w) (cutRight s x)⟩

def excessFamily : Family := ⟨fun x ↦ excessScalar x w p,
    fun x ↦ p.contour s (excessLeft w x) (excessRight x s)⟩

end Profiles

variable (u : Smoothed s)

def termsLeft :=
  read u.W (s.K s.R) - (right s.R u.W).val t +
  s.β*((slice s.R u.Y).val t - read u.Y (s.K s.R))

def termsRight :=
  (slice (s.H+s.β • s.P) u.L).val t - read u.L (s.K (s.H+s.β • s.P))

def termsExcess :=
  s.v/s.m - (right s.R u.W).val t + s.β * (both s.R u.Y).val t +
    (both (s.H+s.β • s.P) u.L).val t

theorem add_val (f g : Test) : (f+g).val t = f.val t + g.val t := rfl
theorem sub_val (f g : Test) : (f-g).val t = f.val t - g.val t := rfl
theorem scale_val (a : ℝ) (f : Test) : (a • f).val t = a * f.val t := rfl
theorem fixed_val (a : ℝ) : (fixed a).val t = a := rfl

end Ruler170.Shares
