module

public import Ruler170.AffineLoss

/-!
# Two contour costs vanish at zero variance

The second moment of the initial difference law vanishes. No
pointwise values of an approximating sequence are needed.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Domain
variable {B : Source} {u : Front} (d : Domain B u) (h : u.V = 0)
include d h

theorem point : ∀ᵐ t ∂u.law, t = 0 := by
  have I : Integrable (fun x : ℝ ↦ x^2) u.law := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [d.support] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hx.1,hx.2]
  have z := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) I).mp
    (by rw [d.moment,h,mul_zero])
  filter_upwards [z] with x e
  exact sq_eq_zero_iff.mp e

theorem flat (f : Test) : mean u.law f = f := by
  apply Subtype.ext
  funext x
  rw [mean_apply]
  have E : (fun t ↦ f.val (x-t)) =ᵐ[u.law] fun _ ↦ f.val x := by
    filter_upwards [d.point h] with z hz
    rw [hz,sub_zero]
  rw [integral_congr_ae E,integral_const,smul_eq_mul,d.mass,one_mul]

end Domain

theorem power_zero {k : Tilt} (p : Profiles k) (b : ℝ) :
    Shares.power (contours p b 0 0) = 0 := by
  simp [Shares.power,contours,Spectral.weight,Factor.apply,spread]

namespace Domain
variable {B : Source} {u : Front} (d : Domain B u) (h : u.V = 0)
include d h

theorem ell_free {k : Tilt} (p : Profiles k) :
    Shares.power (contours p u.b u.loL u.hiL) = 0 := by
  rw [Front.loL,Front.hiL,d.flat h,d.flat h,sub_self,sub_self,power_zero]

theorem center_free {k : Tilt} (p : Profiles k) :
    Shares.power (contours p u.b u.loA u.hiA) = 0 := by
  rw [Front.loA,Front.hiA,d.flat h,d.flat h,sub_self,sub_self,power_zero]

end Domain
end Ruler170.Affine
#print axioms Ruler170.Affine.Domain.center_free
