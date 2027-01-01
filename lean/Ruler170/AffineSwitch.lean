module

public import Ruler170.AffineResult

/-!
# Commuting a smoothing average with either orientation of a slice
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Switch
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem sub (x y : X) (f : Test) : right (x-y) f = right x f - right y f := rfl
theorem plus (x y : X) (f : Test) : right (x+y) f = right x f + right y f := rfl
theorem smul (x : X) (a : ℝ) (f : Test) : right (a • x) f = a • right x f := rfl
theorem zero (f : Test) : right Borel.origin f = f := mean_at_zero f

theorem swap (x : X) (f : Test) : right x (mean μ f) = mean μ (right x f) := by
  obtain ⟨ν₁,ν₂,i,j,rfl⟩ := Borel.difference x
  rw [sub,sub,Means.sub]
  exact congrArg₂ (· - ·) (Means.exchange ν₁ μ f) (Means.exchange ν₂ μ f)

theorem slice_eq (x : X) (f : Test) : Borel.slice x f = right x (rev f) := by
  have E : rev (rev f) = f := Subtype.ext (funext fun t ↦ congrArg f.val (neg_neg t))
  rw [right,E]

theorem commute (e : μ.map Neg.neg = μ) (x : X) (f : Test) :
    Borel.both x (mean μ f) = mean μ (Borel.both x f) := by
  rw [Borel.both,Borel.both,slice_eq,slice_eq,← Means.reflect μ _ e,
    swap,swap,Means.add]

theorem const (a : μ.real univ = 1) (c : ℝ) : mean μ (fixed c) = fixed c := by
  apply Subtype.ext
  funext t
  rw [mean_apply]
  simp only [fixed_val,integral_const,smul_eq_mul,a,one_mul]

end Switch
end Ruler170.Affine
#print axioms Ruler170.Affine.Switch.commute
