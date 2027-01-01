module

public import Ruler170.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Phase representatives and the single reflection at the root -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers Reduction

def Polar (x y θ : ℝ) : Prop :=
  x = √(x^2+y^2)*cos θ ∧ y = √(x^2+y^2)*sin θ

theorem polar (x y : ℝ) : ∃ θ ∈ Ioc (-π) π, Polar x y θ := by
  let z : ℂ := ⟨x,y⟩
  have E : ‖z‖ = √(x^2+y^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(x*x+y*y) = _
    rw [pow_two,pow_two]
  exact ⟨z.arg,z.arg_mem_Ioc,by
    unfold Polar
    rw [← E,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    exact ⟨rfl,rfl⟩⟩

def phase (μ : Measure ℝ) (t θ : ℝ) := Polar (re μ t) (im μ t) θ

def project (μ : Measure ℝ) (t θ : ℝ) := re μ t*cos θ + im μ t*sin θ
def normal (μ : Measure ℝ) (t θ : ℝ) := im μ t*cos θ - re μ t*sin θ

variable {μ : Measure ℝ} {t θ φ : ℝ}

theorem projection (h : phase μ t φ) (θ : ℝ) :
    project μ t θ = √(power μ t)*cos (φ-θ) ∧ normal μ t θ = √(power μ t)*sin (φ-θ) := by
  have a : re μ t = √(power μ t)*cos φ := h.1
  have b : im μ t = √(power μ t)*sin φ := h.2
  unfold project normal
  rw [a,b,cos_sub,sin_sub]
  constructor <;> ring

theorem projected [IsFiniteMeasure μ] (t θ : ℝ) :
    (∫ x, cos (t*(x-1/2)-θ) ∂μ) = project μ t θ := by
  have i := (good_c t).integrable μ
  have j := (good_d t).integrable μ
  unfold c at i
  unfold d at j
  simp_rw [cos_sub]
  rw [integral_add (i.mul_const _) (j.mul_const _),integral_mul_const,integral_mul_const]
  rfl

theorem mirrored (μ : Measure ℝ) (t : ℝ) :
    re (reflect μ) t = re μ t ∧ im (reflect μ) t = -im μ t := by
  have e (x : ℝ) : t*(1-x-1/2) = -(t*(x-1/2)) := by ring
  unfold reflect re im
  rw [integral_map (by fun_prop) (good_c t).meas.aestronglyMeasurable,
    integral_map (by fun_prop) (good_d t).meas.aestronglyMeasurable]
  simp only [c,d,e,cos_neg,sin_neg,integral_neg,and_self]

theorem orientation (μ : Measure ℝ) (t : ℝ) :
    (∃ θ ∈ Icc (-π) 0, phase μ t θ) ∨ ∃ θ ∈ Icc (-π) 0, phase (reflect μ) t θ := by
  obtain ⟨φ,h,p⟩ := polar (re μ t) (im μ t)
  rcases le_total φ 0 with l|l
  · exact Or.inl ⟨φ,⟨h.1.le,l⟩,p⟩
  refine Or.inr ⟨-φ,⟨neg_le_neg h.2,neg_nonpos.mpr l⟩,?_⟩
  unfold phase Polar
  rw [(mirrored μ t).1,(mirrored μ t).2,neg_sq,cos_neg,sin_neg,mul_neg,neg_inj]
  exact p

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.orientation
