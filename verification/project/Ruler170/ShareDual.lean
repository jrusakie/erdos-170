module

public import Ruler170.ShareMeans

/-!
# Transposing the slices in the linear terms

All the equalities hold at individual values of the parameter,
including atoms of the gap and excess measures.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def mirrorAt (t : ℝ) (f : Test) := shift t (rev f)

theorem mirrorAt_apply (t : ℝ) (f : Test) (x : ℝ) :
    (mirrorAt t f).val x = f.val (t-x) := congrArg f.val (neg_sub x t)

theorem left_read (t : ℝ) (f : Test) (ν : X) :
    read (shift t f) ν = (slice ν f).val t := rfl

theorem right_read (t : ℝ) (f : Test) (ν : X) :
    read (mirrorAt t f) ν = (right ν f).val t := rfl

theorem first_at (f g : Test) (h : Integrable g.val) (t : ℝ) :
    dot f.val (shift (-t) g).val = (slice (signed g.val h) f).val t := by
  change (∫ x, f.val x * g.val (x- -t)) = read (shift t f) (signed g.val h)
  rw [signed_read]
  change _ = ∫ x, g.val x * f.val (x-t)
  rw [← integral_add_right_eq_self (fun x ↦ g.val x * f.val (x-t)) t]
  simp only [add_sub_cancel_right,sub_neg_eq_add,mul_comm (f.val _) (g.val _)]

theorem second_at (f g : Test) (h : Integrable g.val) (t : ℝ) :
    dot f.val (mirrorAt t g).val = (right (signed g.val h) f).val t := by
  rw [← right_read,signed_read,dot]
  simp only [mirrorAt_apply]
  rw [← integral_sub_left_eq_self (fun x ↦ g.val x * f.val (t-x)) volume t]
  simp only [sub_sub_cancel,mul_comm (f.val _) (g.val _)]

theorem shift_mean (μ : Measure ℝ) [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    (f g : Test) (h : Integrable f.val) :
    dot f.val (mean μ g).val = dot (mean μ f).val g.val := by
  have E : Signal f.val := ⟨good f,h⟩
  have b := overlap_good h (good g)
  have c := integral_map (μ := μ) measurable_neg.aemeasurable b.meas.aestronglyMeasurable
  rw [a] at c
  have e (q : Test) : (mean μ q).val = spread μ q.val := funext (mean_apply _ _)
  rw [e,e,left_dot μ E (good g),c]
  simpa only [zero_sub,overlap,add_zero,dot] using E.right μ (good g) 0

theorem sub_test (f g r : Test) (h : Integrable f.val) :
    dot f.val (g-r).val = dot f.val g.val - dot f.val r.val := by
  change (∫ x, f.val x * (g.val x - r.val x)) = _
  simp only [mul_sub]
  exact integral_sub (Borel.product h g) (Borel.product h r)

theorem add_test (f g r : Test) (h : Integrable f.val) :
    dot f.val (g+r).val = dot f.val g.val + dot f.val r.val := by
  change (∫ x, f.val x * (g.val x + r.val x)) = _
  simp only [mul_add]
  exact integral_add (Borel.product h g) (Borel.product h r)

end Ruler170.Shares
#print axioms Ruler170.Shares.shift_mean
