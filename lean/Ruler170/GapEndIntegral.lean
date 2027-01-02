module

public import Ruler170.GapEndLine

/-! Integración sobre la ventana derecha antes de promediar el desplazamiento. -/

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

theorem fade_int (t : ℝ) : IntegrableOn (fade t) (Ioc (1-t) 1) := by
  exact (integrable_const _).sub ((wedge_int (1-t) t).integrableOn.const_mul _)

theorem fade_area {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioc (1-t) 1, fade t x) = t-1.47*t^2 := by
  have E : ∀ x ∉ Ioc (1-t) 1, wedge (1-t) t x = 0 := by
    intro x h
    rw [wedge,max_eq_left ht,sub_add_cancel,indicator_of_notMem h]
  unfold fade
  rw [integral_sub (integrable_const _) ((wedge_int (1-t) t).integrableOn.const_mul _),
    setIntegral_const,Real.volume_real_Ioc_of_le (by linarith only [ht]),
    smul_eq_mul,sub_sub_cancel,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero E,wedge_area,negSquare,
    min_eq_left (neg_nonpos.mpr ht)]
  ring

def endFace (t : ℝ) : X := Borel.lift (volume.restrict (Ioc (1-t) 1))

theorem face_slice (t z : ℝ) (f : Test) :
    (Borel.slice (endFace t) f).val z = ∫ x in Ioc (1-t) 1, f.val (x-z) := rfl

theorem end_slice {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {t z : ℝ} (ht : t ∈ Icc 0 u.b) (hz : z ≤ 0.11) :
    (Borel.slice (endFace t) ((1/u.A) • u.panel - acting u.b u.shape)).val z ≤
      0.017952 * (t-1.47*t^2) * exp (-4*z) + 0.585 * negSquare (-z) := by
  let f := (1/u.A) • u.panel - acting u.b u.shape
  have i : IntegrableOn (fun x ↦ f.val (x-z)) (Ioc (1-t) 1) :=
    (Borel.good (shift z f)).integrable _
  have j := (fade_int t).const_mul (0.017952 * exp (-4*z))
  have a := (wedge_int (1-t) z).integrableOn (s := Ioc (1-t) 1)
  have e : (∫ x in Ioc (1-t) 1, f.val (x-z)) ≤
      ∫ x in Ioc (1-t) 1, 0.017952 * exp (-4*z) * fade t x + 1.17 * wedge (1-t) z x := by
    refine integral_mono_ae i (j.add (a.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact end_upper d ht hx hz
  have m := setIntegral_le_integral (s := Ioc (1-t) 1) (wedge_int (1-t) z)
    (ae_of_all _ (wedge_nonneg _ _))
  rw [wedge_area] at m
  rw [integral_add j (a.const_mul _),integral_const_mul,integral_const_mul,fade_area ht.1] at e
  exact e.trans (by linarith only [m])

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.fade_area
#check @Gap.face_slice
#check @Gap.end_slice
#print axioms Gap.fade_area
#print axioms Gap.face_slice
#print axioms Gap.end_slice
