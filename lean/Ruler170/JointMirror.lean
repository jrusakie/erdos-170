module

public import Ruler170.JointArchIntegral

/-! Simetrización de la norma regular y restricción de un producto a la caja. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


theorem mirror_int {F : ℝ × ℝ → ℝ} (h : IntegrableOn F box plane) :
    IntegrableOn (fun z : ℝ × ℝ ↦ F z.swap) box plane := by
  unfold IntegrableOn box plane at *
  rw [← Measure.prod_restrict] at *
  exact h.swap

theorem mirror_add {F : ℝ × ℝ → ℝ} (h : IntegrableOn F box plane) :
    (∫ z in box, F z + F z.swap ∂plane) = 2 * ∫ z in box, F z ∂plane := by
  rw [integral_add h (mirror_int h),box,plane,setIntegral_prod_swap,two_mul]

theorem hs_mirror {A : Array2} {F : ℝ × ℝ → ℝ} (h : IntegrableOn F box plane)
    (e : ∀ x ∈ mesh, ∀ y ∈ mesh, A.val x y ^ 2 + A.val y x ^ 2 ≤ F (x,y) + F (y,x)) :
    A.hs ≤ ∫ z in box, F z ∂plane := by
  have E := setIntegral_mono_on (A.hs_int.add (mirror_int A.hs_int))
    (h.add (mirror_int h)) box_meas (fun z hz ↦ e z.1 hz.1 z.2 hz.2)
  change (∫ z in box, A.val z.1 z.2 ^ 2 + A.val z.swap.1 z.swap.2 ^ 2 ∂plane) ≤
    ∫ z in box, F z + F z.swap ∂plane at E
  rw [mirror_add A.hs_int,mirror_add h] at E
  exact le_of_mul_le_mul_left E (by norm_num : (0:ℝ) < 2)

def weighted {f : ℝ → ℝ} (g : Borel.Good f) (s W : ℝ × ℝ → ℝ) (a : Continuous s)
    (b : Continuous W) : Array2 where
  val x y := box.indicator (fun z ↦ f (s z) * W z) (x,y)
  meas := ((g.meas.comp a.measurable).mul b.measurable).indicator box_meas
  bound := by
    obtain ⟨C,c⟩ := g.bdd
    have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
    obtain ⟨D,d⟩ := B.exists_bound_of_continuousOn b.continuousOn
    have p := le_trans (abs_nonneg _) (c 0)
    refine ⟨C*|D|,fun x y ↦ ?_⟩
    by_cases h : (x,y) ∈ box
    · rw [indicator_of_mem h,abs_mul]
      exact mul_le_mul (c _) ((Real.norm_eq_abs _).symm.trans_le ((d _ h).trans (le_abs_self D)))
        (abs_nonneg _) p
    rw [indicator_of_notMem h,abs_zero]
    positivity

theorem weighted_eq {f : ℝ → ℝ} (g : Borel.Good f) (s W : ℝ × ℝ → ℝ) (a : Continuous s)
    (b : Continuous W) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    (weighted g s W a b).val x y = f (s (x,y)) * W (x,y) :=
  indicator_of_mem (show (x,y) ∈ box from ⟨p,q⟩) (fun z ↦ f (s z) * W z)

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @hs_mirror
#check @weighted_eq
#print axioms hs_mirror
#print axioms weighted_eq
