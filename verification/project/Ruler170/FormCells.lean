module

public import Ruler170.FormGrid

/-!
# Orthogonal projection onto the open cells

Endpoints are excluded from the cells. The residual is kept on the
entire line, so no support assumption is needed for the orthogonality
or the exact identity for the omitted energy.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def step (x : Cell → ℝ) := ∑ i, x i • unit i
def low (f : ℝ → ℝ) := step (coeff f)
def omitPart (f : ℝ → ℝ) := f - low f

theorem step_frame (x : Cell → ℝ) : Frame (step x) :=
  Frame.sum (fun i ↦ (unit_frame i).smul (x i))

variable (f : ℝ → ℝ) (x : Cell → ℝ)

theorem low_frame : Frame (low f) := step_frame _

theorem coefficient (i : Cell) : dot f (unit i) = coeff f i := by
  have E : (fun t ↦ f t * unit i t) = (cell i).indicator (fun t ↦ f t / √dx) := by
    funext t
    by_cases h : t ∈ cell i
    · rw [unit,indicator_of_mem h,indicator_of_mem h,mul_one_div]
    rw [unit,indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  rw [dot,E,integral_indicator (show MeasurableSet (cell i) from measurableSet_Ioo),integral_div]
  rfl

theorem cells_disjoint : Pairwise (fun i j ↦ Disjoint (cell i) (cell j)) := by
  intro i j h
  rcases lt_or_gt_of_ne h with a|a
  · exact ordered a
  exact (ordered a).symm

theorem step_eq {i : Cell} {t : ℝ} (h : t ∈ cell i) : step x t = x i * (1/√dx) := by
  rw [step,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [Pi.smul_apply,smul_eq_mul,unit,indicator_of_mem h]
  · intro j _ e
    have H := disjoint_left.mp (cells_disjoint e)
    rw [Pi.smul_apply,smul_eq_mul,unit,indicator_of_notMem (fun a ↦ H a h),mul_zero]
  simp

theorem step_coeff : coeff (step x) = x := by
  funext i
  have E : (∫ t in cell i, step x t) = ∫ _ in cell i, x i * (1/√dx) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ e ↦ step_eq x e)
  rw [coeff,E,setIntegral_const,width,smul_eq_mul]
  have h := dx_pos
  field_simp
  linarith only [congrArg (fun y ↦ x i * y) (sq_sqrt h.le)]

variable {f}

theorem against_step (a : Signal f) :
    dot f (step x) = ∑ i, x i * coeff f i := by
  rw [step,dot_sum a (fun i ↦ scaled (x i) (unit_frame i).signal)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dot_mul,coefficient]

theorem step_weight : Spectral.weight (step x) = Gram.norm2 x := by
  rw [← square,against_step _ (step_frame x).signal,step_coeff]
  simp only [Gram.norm2,sq]

theorem low_weight (f : ℝ → ℝ) : Spectral.weight (low f) = Gram.norm2 (coeff f) :=
  step_weight _

theorem omit_signal (a : Signal f) : Signal (omitPart f) := a.sub (low_frame f).signal
theorem omit_frame (a : Frame f) : Frame (omitPart f) := a.sub (low_frame f)

theorem orthogonal (a : Signal f) : dot (omitPart f) (step x) = 0 := by
  rw [omitPart,symm,dot_sub (step_frame x).signal a (low_frame f).signal,symm _ f,symm _ (low f),
    against_step x a,against_step x (low_frame f).signal,low,step_coeff,sub_self]

theorem omit_weight (a : Signal f) : Spectral.weight (omitPart f) = rest f := by
  have e : dot (omitPart f) (low f) = 0 := orthogonal _ a
  have b : dot f (low f) = Gram.norm2 (coeff f) := by
    rw [low,against_step _ a]
    simp only [Gram.norm2,sq]
  have E : dot (omitPart f) (omitPart f) = dot (omitPart f) (f - low f) := rfl
  rw [← square,E]
  rw [dot_sub (omit_signal a) a (low_frame f).signal,e,sub_zero,symm,omitPart,
    dot_sub a a (low_frame f).signal,square,b]
  rfl

end Ruler170.Forms
#print axioms Ruler170.Forms.omit_weight
