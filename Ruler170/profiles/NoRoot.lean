module

public import Profiles.LawArc
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Failure of the positive subordinate autocorrelation root

This is written in unnormalized measures. Dividing the identity of
measures by the square of the mass gives the probability form (4.3).
Any subordinate positive root in (4.4) would give a measure ρ below.
-/
@[expose] public section
open MeasureTheory SparseRulers SparseRulers.Profiles
open scoped ENNReal NNReal
namespace Ruler170.Example
open Ruler170.Pairs
variable {p : ℝ}

instance ref_finite : IsFiniteMeasure (reference p) := by
  unfold reference
  infer_instance

theorem decomposition : reference p ≤ diff (pushed p) := by
  rw [pushed,←push_diff]
  exact Measure.map_mono admissible.2 wind_meas

private theorem numeric {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x^2 + 2 = (10001341/6400000:ℝ)^2)
    (ha : y^2 = (3133/5000:ℝ)^2) (hd : y+z = x)
    (hgap : (5:ℝ)/4*(2*width) ≤ z^2+2*width) : False := by
  have hx : x < 665/1000 := by nlinarith only [ht]
  have hy' : y = 3133/5000 := by nlinarith only [hy,ha]
  have hz' : z < 384/10000 := by linarith only [hx,hy',hd]
  unfold width at hgap
  nlinarith only [hgap,hz,hz']

theorem no_subordinate (hp : 1+width < p) (ρ : Measure (AddCircle p))
    (hdom : ρ ≤ pushed p) (he : diff ρ + reference p = diff (pushed p)) : False := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hdom
  have hs (x : AddCircle p) (hx : x ≠ 0) : pushed p {x} = 0 := by
    rw [pushed_point hp,ite_eq_right hx]
  have hs' (x : AddCircle p) (hx : x ≠ 0) : ρ {x} = 0 :=
    le_antisymm ((hdom _).trans (hs _ hx).le) bot_le
  have hg : ρ (arc p) = 0 := le_antisymm ((hdom _).trans (pushed_gap hp).le) bot_le
  have identity (E : Set (AddCircle p)) :
      (diff ρ).real E + (reference p).real E = (diff (pushed p)).real E := by
    rw [←measureReal_add_apply,he]
  refine numeric (x:=ρ.real Set.univ) (y:=ρ.real {0}) (z:=ρ.real {0}ᶜ)
    measureReal_nonneg measureReal_nonneg ?_ ?_
    (measureReal_add_measureReal_compl (measurableSet_singleton _)) ?_
  · have hh := identity Set.univ
    simp only [measureReal_def,Pairs.total,ENNReal.toReal_pow,reference_total,pushed_total] at hh
    exact hh
  · have hh := identity {0}
    rw [measureReal_def,measureReal_def,measureReal_def,diagonal _ hs',diagonal _ hs,
      pushed_point hp,ite_eq_left rfl,seg_point hp,ENNReal.toReal_zero,add_zero,ENNReal.toReal_pow,
      ENNReal.toReal_pow,ENNReal.coe_toReal,val_fixed] at hh
    exact hh
  · have lo := ENNReal.toReal_mono (measure_ne_top _ _) (huge hp)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith [width_pos])] at lo
    have hu := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top ρ _))
      (in_gap ρ arc_meas arc_symmetric hg)
    rw [ENNReal.toReal_pow] at hu
    have hh := identity (arc p)
    simp only [measureReal_def,reference,arc_eval hp width_le le_rfl,
      ENNReal.toReal_ofReal (by linarith [width_pos] : (0:ℝ) ≤ 2*width)] at hh
    exact (lo.trans hh.ge).trans (add_le_add_left hu _)

theorem obstruction (hp : 1+width < p) :
    ∃ σ : Measure (AddCircle p), σ + reference p = diff (pushed p) ∧
      ∀ ρ : Measure (AddCircle p), ρ ≤ pushed p → diff ρ ≠ σ := by
  refine ⟨_, Measure.sub_add_cancel_of_le decomposition,fun ρ hρ he ↦ no_subordinate hp ρ hρ ?_⟩
  rw [he,Measure.sub_add_cancel_of_le decomposition]
end Ruler170.Example
#print axioms Ruler170.Example.obstruction
