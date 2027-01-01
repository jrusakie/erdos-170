module

public import Ruler170.ReserveHinge

/-! Una corrección positiva uniforme para el coeficiente negativo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



def allowance (u : Front) (k : Tilt) := mean k.K (mean u.law (hinge u.b))

theorem allowance_pos (u : Front) (k : Tilt) (x : ℝ) : 0 ≤ (allowance u k).val x := by
  rw [allowance,mean_apply]
  apply integral_nonneg
  intro s
  change 0 ≤ (mean u.law (hinge u.b)).val (x-s)
  rw [mean_apply]
  exact integral_nonneg fun _ ↦ hinge_ge _ _

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem first_mean {x c : ℝ} (h : x ∈ Icc (u.b-0.11) 1.11) (p : 0 ≤ c) (q : c ≤ 0.004679) :
    c*(lowWave u).val x ≤ (mean u.law (defectW u)).val x +
      (c*135)*(mean u.law (hinge u.b)).val x := by
  have I : Integrable (fun z ↦ max (u.b-(x-z)) 0) u.law :=
    Gap.law_int d (by fun_prop)
  have L := mul_le_mul_of_nonneg_left (wave_band d h).2.1 p
  have J := mul_le_mul_of_nonneg_left (jensen d (x := x)) (by norm_num : (0:ℝ) ≤ 9.1573)
  refine L.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl J) p).trans ?_)
  rw [prob,mean_apply,mean_apply,mean_apply,← integral_const_mul,← integral_const_mul,
    ← integral_add ((mean_int _ (stepBelow u.b) x).const_mul _) (I.const_mul _),
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (mean_int _ (defectW u) x) ((mean_int _ (hinge u.b) x).const_mul _)]
  refine integral_mono_ae ((((mean_int _ (stepBelow u.b) x).const_mul _).add
      (I.const_mul _)).const_mul _) ((mean_int _ (defectW u) x).add
      ((mean_int _ (hinge u.b) x).const_mul _)) ?_
  filter_upwards [d.support] with z hz
  rw [mul_assoc c 135]
  exact point_loss d ⟨by linarith only [h.1,hz.2],by linarith only [h.2,hz.1]⟩ p q

theorem covered (k : Tilt) {x c : ℝ} (h : x ∈ Icc u.b 1) (p : 0 ≤ c) (q : c ≤ 0.004679) :
    c*(slope u k).val x ≤ (u.r₂ k).val x + (c*135)*(allowance u k).val x := by
  refine (mul_le_mul_of_nonneg_left (slope_range d k x h).2 p).trans ?_
  rw [r₂_eq,allowance,mean_apply,mean_apply,mean_apply,← integral_const_mul,
    ← integral_const_mul,← integral_add (mean_int _ _ _) ((mean_int _ _ _).const_mul _)]
  refine integral_mono_ae ((mean_int _ _ _).const_mul _)
    ((mean_int _ _ _).add ((mean_int _ _ _).const_mul _)) ?_
  filter_upwards [k.band] with s hs
  exact first_mean d ⟨by linarith only [h.1,hs.2],by linarith only [h.2,hs.1]⟩ p q

theorem corrected (k : Tilt) (h : u.β ≤ 0) :
    Positive (u.debt k + ((-u.β)*135) • density u.b (allowance u k)) := by
  rw [better u k d.even,add_right_comm]
  apply Positive.plus _ ((positive_P₁ d).cost u.b k)
  change Positive (cutMap u.b _ + _ • cutMap u.b _)
  rw [← map_smul,← map_add]
  apply Positive.density
  intro x hx
  simp only [add_val,scale_val]
  linarith only [covered d k hx (neg_nonneg.mpr h) (by linarith only [d.limits.1])]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.first_mean
#check @Reserve.covered
#check @Reserve.corrected
#print axioms Reserve.first_mean
#print axioms Reserve.covered
#print axioms Reserve.corrected
