module

public import Ruler170.AffineWeights

/-!
# Testing the coefficients against the actual signed residual

The orientation of the weighted law is fixed by the right slice.
No reflection symmetry of that law is used.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def cost (b : ℝ) (k : Tilt) (m : X) := weighted b (corr (lift k.H) m)

variable (s : Setting) (k : Tilt)

theorem weighted_eq : acting s.b (residual s) = s.sourceTest := by
  apply Subtype.ext
  funext t
  change mask s.b t * s.D t = Borel.weight s.b t * s.D t
  by_cases e : t ∈ Icc s.b 1
  · rw [mask,indicator_of_mem e]
  rw [s.piece.off t e,mul_zero,mul_zero]

theorem high (m : X) : read (residual s) (cost s.b k m) = read (mean k.H s.sourceTest) m := by
  change read (acting s.b (residual s)) (corr (lift k.H) m) = _
  rw [weighted_eq,mean,read_right]

theorem low (f : Test) : read (residual s) (density s.b f) = read f s.R := by
  have E : read f s.R = ∫ t, s.D t * f.val t := signed_read s.D s.piece.integrable f
  rw [density,signed_read,E]
  apply integral_congr_ae
  filter_upwards with t
  change (Icc s.b 1).indicator f.val t * s.D t = _
  by_cases h : t ∈ Icc s.b 1
  · rw [indicator_of_mem h,mul_comm]
  rw [s.piece.off t h,mul_zero,zero_mul]

structure Pairing where
  left : Test
  right : Test
  first : Integrable right.val

namespace Pairing
variable (F : Pairing)

def charge (b : ℝ) (k : Tilt) :=
  density b (mean k.K F.left) + cost b k (signed _ F.first)

theorem read_eq {k : Tilt} (p : Profiles k) :
    read (residual s) (F.charge s.b k) =
      pairing (s.components p.T) (p.contour s F.left F.right) := by
  rw [charge,(read _).map_add,low,high,signed_read,p.expansion,dot]
  simp_rw [mul_comm (F.right.val _) _]

end Pairing
end Ruler170.Affine
#print axioms Ruler170.Affine.Pairing.read_eq
