module

public import Ruler170.GapLevels

/-! Primitiva de una suma de impulsos en una sola convolución con el escalón. -/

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

def jump : Jets.Train := [(0,[1])]
def primitive (T : Jets.Train) : Jets.Train := Jets.mix T jump

theorem jump_read (x : ℝ) :
    Jets.read jump x = if 0 ≤ x then 1 else 0 := by
  by_cases a : 0 ≤ x
  · rw [ite_eq_left a,jump,Jets.constant_read _ a,Int.cast_one]
  rw [ite_eq_right a,jump,Jets.read_cons,Jets.atom,Jets.read_nil,
    show edge 0 = 0 by norm_num [edge],ite_eq_right a,zero_add]

theorem times_jump (T : Jets.Train) (t : ℝ) :
    (fun x ↦ Jets.read T x * Jets.read jump (t-x)) = (Iic t).indicator (Jets.read T) := by
  funext x
  simp only [jump_read,sub_nonneg]
  by_cases a : x ≤ t <;> simp [a]

theorem eval_int (T : Jets.Train) (q : ℤ) (t : ℝ) :
    IntegrableOn (Jets.evalT T q) (Iic t) := by
  have x := Jets.train_int T jump t
  rw [times_jump,integrable_indicator_iff measurableSet_Iic] at x
  exact x.integrable.div_const _

theorem primitive_eval (T : Jets.Train) (q : ℤ) (t : ℝ) :
    Jets.evalT (primitive T) q t = ∫ x in Iic t, Jets.evalT T q x := by
  rw [Jets.evalT,primitive,← Jets.train_conv,Jets.conv,times_jump,
    integral_indicator measurableSet_Iic]
  simp only [Jets.evalT,integral_div]

theorem icc_strip {f : ℝ → ℝ} {a c : ℝ} (h : a ≤ c) (i : IntegrableOn f (Iic c)) :
    (∫ x in Ioc a c, f x) = (∫ x in Iic c, f x) - ∫ x in Iic a, f x := by
  have e : Ioc a c = Iic c \ Iic a := by
    ext x
    simp [and_comm]
  rw [e,setIntegral_sdiff measurableSet_Iic i (Iic_subset_Iic.mpr h)]

theorem primitive_diff (T : Jets.Train) (q : ℤ) {a c : ℝ} (h : a ≤ c) :
    (∫ x in Ioc a c, Jets.evalT T q x) =
      Jets.evalT (primitive T) q c - Jets.evalT (primitive T) q a := by
  rw [icc_strip h (eval_int T q c),primitive_eval,primitive_eval]

theorem primitive_int (T : Jets.Train) (q : ℤ) (a c : ℝ) :
    IntegrableOn (Jets.evalT T q) (Ioc a c) :=
  (eval_int T q c).mono_set Ioc_subset_Iic_self

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.eval_int
#check @Gap.primitive_eval
#check @Gap.primitive_diff
#check @Gap.primitive_int
#print axioms Gap.eval_int
#print axioms Gap.primitive_eval
#print axioms Gap.primitive_diff
#print axioms Gap.primitive_int
