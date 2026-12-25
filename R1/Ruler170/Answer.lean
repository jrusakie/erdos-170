import Ruler170.Identification
import Ruler170.Digits

/-!
# The value slot of Google DeepMind Formal Conjectures, Erdős 170

The open answer is instantiated with an absolutely convergent signed binary
series. The terms are given by the integer program in Ruler170.Algorithm.
-/
open scoped Topology
namespace Erdos170

noncomputable def erdos170.answer : ℝ := Ruler170.value

lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by
  apply (target_eq _).mpr
  rw [erdos170.answer, Ruler170.value_eq]
  exact SparseRulers.Reference.tendsto_ruler_minimum

theorem erdos170.effective (n : ℕ) :
    |(Ruler170.numerator n : ℝ) / 2^n - erdos170.answer| < 1 / 2^n :=
  Ruler170.effective n

theorem erdos170.variational :
    erdos170.answer = sInf SparseRulers.Reference.feasibleMasses :=
  Ruler170.value_eq.trans SparseRulers.Reference.rulerConstant_eq_inf

theorem erdos170.rational :
    erdos170.answer = 1 / Real.sqrt (SparseRulers.IntegerSeries.coefficient 2 +
      ∑' j : ℕ, (SparseRulers.IntegerSeries.coefficient (2^(j+2)) -
        SparseRulers.IntegerSeries.coefficient (2^(j+1)))) :=
  tendsto_nhds_unique ((target_eq _).mp erdos170)
    SparseRulers.IntegerSeries.ruler_minimum_series

end Erdos170

#print axioms Erdos170.minimum_eq
#print axioms Erdos170.erdos170.answer
#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.effective
#print axioms Ruler170.digit_range
#print axioms Ruler170.tail
#print axioms Erdos170.erdos170.variational
#print axioms Erdos170.erdos170.rational
