module

public import Ruler170.ShareQuadratic

/-!
# Recovering the actual support of both smoothing measures

It is important that the width here can be smaller than 0.055.
In the point mass case this argument also treats width zero.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

variable {δ : ℝ} {μ ν : Measure ℝ}

def outside (δ : ℝ) := Branches.window (Icc (-(2*δ)) (2*δ))ᶜ measurableSet_Icc.compl

theorem no_tail (a : confined δ μ) (b : confined δ ν) :
    against μ ν (outside δ).val = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [a] with x hx
  change (∫ y, (outside δ).val (x-y) ∂ν) = (0:ℝ)
  apply integral_eq_zero_of_ae
  filter_upwards [b] with y hy
  have E : x-y ∈ Icc (-(2*δ)) (2*δ) :=
    ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  exact indicator_of_notMem (notMem_compl_iff.mpr E) (fun _ ↦ (1:ℝ))

namespace Profiles
variable {k : Tilt} (p : Profiles k)

include p in
theorem width_K : confined (2*p.width) k.K := by
  let I := Icc (-(2*p.width)) (2*p.width)
  have E : k.K.real Iᶜ = ∫ t, (outside p.width).val t ∂k.K :=
    (integral_indicator_one measurableSet_Icc.compl).symm
  have e : k.K.real Iᶜ = 0 := by
    rw [E,p.plain _ (good _)]
    apply Finset.sum_eq_zero
    intro i _
    have a := (p.fits i).1
    have b := (p.fits i).2
    rw [Factor.pairing,no_tail a a,no_tail a b,no_tail b a,no_tail b b]
    ring
  exact mem_ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top k.K Iᶜ)).mp e)

include p in
theorem width_H : confined (2*p.width) k.H :=
  ae_mono k.dom (Measure.ae_smul_measure p.width_K _)

variable (s : Setting) (d : Localization.Data s.a s.b s.μ) (w : Corners s)

include p in
theorem early {x : ℝ} (a : x < s.b-2*p.width) : (s.tests d k w).g.val x = 0 := by
  have L : (mean k.H s.sourceTest).val x = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [p.width_H] with z hz
    exact s.source_piece.off (x-z) (fun e ↦ by linarith only [a,hz.1,e.1])
  have Y : (mean k.K w.Y).val x = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [p.width_K] with z hz
    exact w.leftY (x-z) (by linarith only [a,hz.1])
  change (mean k.H s.sourceTest).val x + s.β * (mean k.K w.Y).val x = 0
  rw [L,Y,mul_zero,add_zero]

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.early
