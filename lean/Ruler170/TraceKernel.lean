module

public import Ruler170.TraceFactors

/-!
# A symmetric kernel on the mesh built from one-dimensional data
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Plan
variable (A : Plan)

theorem meas (a r : ℝ) : Measurable (Function.uncurry (A.raw a r)) := by
  have E := (A.diff_good r).meas.comp (measurable_fst.sub measurable_snd)
  have I := (A.line_good r).meas.comp (measurable_fst.add measurable_snd)
  have P : Measurable (fun z : ℝ × ℝ ↦ exp (-2*(z.1+z.2-2*b₀))) := by fun_prop
  have H : Measurable (fun z : ℝ × ℝ ↦ cosh (2*(z.1-z.2))) := by fun_prop
  exact ((E.mul P).add (I.mul H)).add (measurable_const.mul (pairKernel b₀).meas)

theorem bounded (a r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ mesh, ∀ y ∈ mesh, |A.raw a r x y| ≤ C := by
  obtain ⟨D,d⟩ := (A.diff_good r).bdd
  obtain ⟨L,l⟩ := (A.line_good r).bdd
  have D0 := (abs_nonneg _).trans (d 0)
  have L0 := (abs_nonneg _).trans (l 0)
  refine ⟨D*81+L*81+|1/(2*a)|,by positivity,fun x p y q ↦ ?_⟩
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    unfold row column
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul (d _) (exp_mesh p q Pair.small.le) (abs_nonneg _) D0)
      (mul_le_mul (l _) (cosh_mesh p q) (abs_nonneg _) L0)
  rw [abs_mul,abs_of_nonneg (Pair.pair_bound Pair.pos x y).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (Pair.pair_bound Pair.pos x y).2

def kernel (a r : ℝ) : Kernel where
  val x y := box.indicator (Function.uncurry (A.raw a r)) (x,y)
  meas := (A.meas a r).indicator box_meas
  bound := by
    obtain ⟨C,p,c⟩ := A.bounded a r
    refine ⟨C,fun x y ↦ ?_⟩
    by_cases h : (x,y) ∈ box
    · rw [indicator_of_mem h]
      exact c x h.1 y h.2
    rw [indicator_of_notMem h,abs_zero]
    exact p
  even x y := by
    by_cases h : (x,y) ∈ box
    · rw [indicator_of_mem h,indicator_of_mem (show (y,x) ∈ box from ⟨h.2,h.1⟩)]
      exact A.symm a r y x
    rw [indicator_of_notMem h,indicator_of_notMem
      (show (y,x) ∉ box from fun t ↦ h ⟨t.2,t.1⟩)]

theorem val (a r : ℝ) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    (A.kernel a r).val x y = A.raw a r x y :=
  indicator_of_mem (show (x,y) ∈ box from ⟨p,q⟩) _

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.kernel
