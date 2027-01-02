module

public import Ruler170.GapControlsFit

/-! Las nueve comparaciones escalares cubren a la vez el intervalo completo del parámetro y ambos tramos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

theorem Long.blend {f g : ℝ → ℝ} {e : ℝ} (a : Long f e) (b : Long g e)
    {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : Long (Spill.blend x f g) e := by
  intro t ht s hs
  simp only [Spill.blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (a t ht s hs) (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left (b t ht s hs) h.1]

open Curve

structure Samples : Prop where
  left : Matches .left Curve.low
  center : Matches .center Curve.middle
  right : Matches .right Curve.high

theorem Samples.three (w : Samples) : Three :=
  centered_three (w.left.curves low_ok) (w.center.curves middle_ok) (w.right.curves high_ok)

theorem Samples.long (w : Samples) {u : Front} {A : Axes} {Z : Test}
    (d : Domain (exactSource A Z) u) : Long (R u).val 0.000005 := by
  obtain ⟨x,h,e⟩ := split_beta d.limits
  have a : Long (fixedR (-0.004679)) 0.000005 := w.left.long low_ok
  have b : Long (mid fixedR (-0.004679) 0.006212) 0.000005 := w.center.long middle_ok
  have c : Long (fixedR 0.006212) 0.000005 := w.right.long high_ok
  have z : Long (quadratic fixedR x (-0.004679) 0.006212) 0.000005 :=
    (a.blend b h).blend (b.blend c h) h
  have g : fixedR = fun y ↦ (R (clear u y)).val := by
    funext y
    rw [fixedR,basis_eq d]
  rw [g] at z
  rw [interpolate_R e]
  exact z

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Samples.three
#check @Gap.Samples.long
#print axioms Gap.Samples.three
#print axioms Gap.Samples.long
