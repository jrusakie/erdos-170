module

public import Ruler170.AffineOrigin

/-!
# Complete simplification of the scalar part at the atom
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

def U (u : Front) := u.P + corr u.P u.P
def V₂ (u : Front) := -read (positive u) (U u)
def C (u : Front) := read u.Y (U u)

theorem read_zero (x : X) : read 0 x = 0 := x.val.map_zero

variable {B : Source} {u : Front} (t : B.Ready) (d : Domain B u) (h : u.V = 0)
include t d h

theorem scalar :
    u.constant Zero.tilt = u.β^2 * (V₂ u + u.β * C u) := by
  rw [Front.constant,Front.TW,Front.KKterm,Front.A₁,Front.B₂,Front.r₂,
    W,Y,q d h,l d h,KK d h,simple d h,read_zero,W_slack t d,at_origin,w_zero t d,
    test_p t d,origin_value t d,read_zero,read_zero,add,P₀ d h,(read u.Y).map_zero,
    P₁ d h _ (right_test t d),rho d h,tangent_null d u.Y (right_test t d),
    Front.U₂,K d h,second t d]
  unfold V₂ C U
  ring

theorem floor (v : 2.301765 ≤ V₂ u) (c : |C u| ≤ 12.750071) :
    target u.V u.β ≤ u.constant Zero.tilt := by
  rw [scalar t d h,target,ite_eq_left h,mul_comm (2.22255:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have f : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  have E : |u.β * C u| ≤ 0.006212 * 12.750071 := by rw [abs_mul]; gcongr
  linarith only [v,(abs_le.mp E).1]

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.floor
