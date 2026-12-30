module

public import Ruler170.LaplaceProject
public import Ruler170.ShareContour

/-!
# Testing damped transforms on arbitrary finite measures on the segment
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches.Trees.Turn

def view (X Y : ℝ) (s : ℂ) {f : ℝ → ℝ} (h : Continuous f) : Test :=
  ⟨(Icc (0:ℝ) 1).indicator (fun x ↦ plane X Y (damp s (f x))),
    (Shares.restricted (by unfold plane damp; fun_prop)).good⟩

theorem view_minor {w : Panel} {X Y : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (h : Continuous f) (p : Minor w (fun x ↦ plane X Y (damp s (f x)))) :
    Minor w (view X Y s h).val := by
  obtain ⟨l,r,k⟩ := p
  refine ⟨l,r,?_⟩
  intro x j hx u v hu hv e t
  have y : x ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_trans ?_ hx.range.1,le_trans hx.range.2 ?_⟩
    · unfold tick; positivity
    unfold tick
    rw [div_le_one (by norm_num)]
    exact_mod_cast hx.bound
  simp only [view,indicator_of_mem y]
  exact k x j hx u v hu hv e t

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
include a

theorem view_eval (X Y : ℝ) (s : ℂ) {f : ℝ → ℝ} (h : Continuous f) :
    action μ (view X Y s h) = plane X Y (∫ x, damp s (f x) ∂μ) := by
  have k : Integrable (fun x ↦ damp s (f x)) μ := on_segment a (by unfold damp; fun_prop)
  change (∫ x, (view X Y s h).val x ∂μ) = _
  calc
    _ = ∫ x, plane X Y (damp s (f x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [a] with x hx using indicator_of_mem hx (fun z ↦ plane X Y (damp s (f z)))
    _ = _ := by
      unfold plane
      refine (integral_add (k.re.const_mul X) (k.im.const_mul Y)).trans ?_; rw [integral_const_mul,
        integral_const_mul]
      exact congrArg₂ (·+·) (congrArg (X*·) (integral_re k)) (congrArg (Y*·) (integral_im k))

theorem view_P (X Y : ℝ) (s : ℂ) :
    action μ (view X Y s continuous_id) = plane X Y (P μ s) :=
  view_eval a X Y s continuous_id

theorem view_Q (X Y : ℝ) (s : ℂ) :
    action μ (view X Y s (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ 1-x))) =
      plane X Y (Q μ s) := by
  rw [view_eval a]
  simp only [damp,Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_one,Q]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @view_eval
#print axioms view_minor
#print axioms view_P
#print axioms view_Q
