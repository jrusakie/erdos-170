module

public import Ruler170.ShareArguments
public import Ruler170.Probes

/-!
# Pointwise majorants from clipping

The extremal source terms depend only on the cluster mass and
the reference functions. The convolution here uses the positive
tilted kernel including all mixture weights.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable (s : Setting) (k : Tilt)

def panel : Test :=
  ⟨(Icc s.b 1).indicator (Borel.weight s.b),
    (restricted (by unfold Borel.weight; fun_prop)).good⟩

def minus : Test := ⟨fun x ↦ (panel s).val x * (shape s).val x,
  (times (restricted (by unfold Borel.weight; fun_prop)) (good (shape s))).good⟩

def upperSource : Test := (1/s.A) • panel s - minus s

def lowerPhi := mean k.H (minus s)
def upperPhi := mean k.H (upperSource s)

theorem bracket (t : ℝ) :
    -(minus s).val t ≤ s.sourceTest.val t ∧ s.sourceTest.val t ≤ (upperSource s).val t := by
  change -((panel s).val t * (shape s).val t) ≤
    Borel.weight s.b t * (Split.density s.μ s.b t - (shape s).val t) ∧
    Borel.weight s.b t * (Split.density s.μ s.b t - (shape s).val t) ≤
      (1/s.A) * (panel s).val t - (panel s).val t * (shape s).val t
  by_cases a : t ∈ Icc s.b 1
  · have e : (panel s).val t = Borel.weight s.b t := indicator_of_mem a _
    have h := Split.limits s.small s.b t
    have H := mul_nonneg (weight_pos s.b t).le h.1
    have E : Borel.weight s.b t * Split.density s.μ s.b t ≤ Borel.weight s.b t * (1/s.A) :=
      mul_le_mul_of_nonneg_left h.2 (weight_pos _ _).le
    rw [e]
    constructor <;> linarith only [H,E]
  have e : (panel s).val t = 0 := indicator_of_notMem a _
  rw [e,(shape_piece s).off _ a,(Split.bounded s.small s.b).off _ a]
  simp

theorem phi (t : ℝ) :
    -(lowerPhi s k).val t ≤ (mean k.H s.sourceTest).val t ∧
    (mean k.H s.sourceTest).val t ≤ (upperPhi s k).val t := by
  rw [lowerPhi,upperPhi,mean_apply,mean_apply,mean_apply,← integral_neg]
  exact ⟨integral_mono (mean_int _ _ _).neg (mean_int _ _ _) fun _ ↦ (bracket s _).1,
    integral_mono (mean_int _ _ _) (mean_int _ _ _) fun _ ↦ (bracket s _).2⟩

theorem upper_int : Integrable (upperPhi s k).val := by
  have E : Signal (panel s).val := restricted (by unfold Borel.weight; fun_prop)
  have L : Signal (minus s).val := times E (good (shape s))
  have C : Signal (upperSource s).val := (scaled (1/s.A) E).sub L
  have a : (upperPhi s k).val = spread k.H (upperSource s).val := funext (mean_apply _ _)
  rw [a]
  exact (C.smeared k.H).first

theorem lower_average (t : ℝ) :
    -(mean (kernel s.μ) (lowerPhi s k)).val t ≤
      (mean (kernel s.μ) (mean k.H s.sourceTest)).val t := by
  rw [mean_apply,mean_apply,← integral_neg]
  exact integral_mono (mean_int _ _ _).neg (mean_int _ _ _) fun _ ↦ (phi s k _).1

end Ruler170.Shares
#print axioms Ruler170.Shares.phi
