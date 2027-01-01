module

public import Ruler170.ShareShape

/-!
# The two arguments of a coefficient before removing the jumps

The functions supplied to the filter do not contain the residual.
The displacement of the cluster acts only in the first two arguments.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable {s : Setting} (w : Corners s) (t : ℝ)

def gapLeft := mean (kernel s.μ) (adjusted w) - shift t (adjusted w)
def gapRight (s : Setting) := shift (-t) (shape s) - mean (kernel s.μ) (shape s)

def excessLeft := fixed (1/s.m) - mirrorAt t w.W +
  s.β • (shift t w.Y + mirrorAt t w.Y)
def excessRight (s : Setting) := shift (-t) (shape s) + mirrorAt t (shape s)

theorem through (s : Setting) (f : Test) (ν : X) :
    read (mean (kernel s.μ) f) ν = read f (s.K ν) := read_right _ _ _

theorem through_shape (s : Setting) (f : Test) (h : Integrable f.val) :
    dot f.val (mean (kernel s.μ) (shape s)).val = read f (s.K (s.H+s.β • s.P)) := by
  rw [shift_mean _ (kernel_even s.μ) _ _ h,symm,← through s,
    ← shape_signed s,signed_read]
  rfl

theorem gap_right (s : Setting) (f : Test) (h : Integrable f.val) :
    dot f.val (gapRight t s).val =
      (slice (s.H+s.β • s.P) f).val t - read f (s.K (s.H+s.β • s.P)) := by
  rw [gapRight,sub_test _ _ _ h,first_at _ _ (shape_piece s).integrable,
    shape_signed,through_shape s f h]

theorem excess_right (s : Setting) (f : Test) (h : Integrable f.val) :
    dot f.val (excessRight t s).val = (both (s.H+s.β • s.P) f).val t := by
  rw [excessRight,add_test _ _ _ h,first_at _ _ (shape_piece s).integrable,
    second_at _ _ (shape_piece s).integrable,shape_signed]
  rfl

variable (k : Tilt)

theorem gap_left :
    read (mean k.K (gapLeft w t)) s.R =
      read (mean k.K w.W) (s.K s.R) - (right s.R (mean k.K w.W)).val t +
      s.β * ((slice s.R (mean k.K w.Y)).val t - read (mean k.K w.Y) (s.K s.R)) := by
  rw [gapLeft,Means.sub,Means.exchange,Means.translate,read_sub,through,adjusted,
    Means.sub,Means.smul,read_sub,read_smul,
    _root_.map_sub (shift t), (shift t).map_smul,read_sub,read_smul,
    left_read,left_read,right,rev_eq (k.even _ w.even)]
  ring

theorem excess_left :
    read (mean k.K (excessLeft w t)) s.R =
      s.v/s.m - (right s.R (mean k.K w.W)).val t + s.β * (both s.R (mean k.K w.Y)).val t := by
  simp only [excessLeft,mirrorAt,Means.add,Means.sub,Means.constant,Means.smul,
    Means.translate,Means.reflect _ _ k.symm,read_add,read_sub,read_smul,
    read_fixed,s.total_R,left_read,right]
  change 1 / s.m * s.v - _ + s.β * _ = s.v/s.m - _ +
    s.β * ((slice s.R (mean k.K w.Y)).val t + (slice s.R (rev (mean k.K w.Y))).val t)
  ring

end Ruler170.Shares
#print axioms Ruler170.Shares.gap_left
