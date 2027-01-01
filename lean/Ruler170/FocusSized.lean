module

public import Ruler170.FocusBalance
public import Ruler170.DriftWindowRate

/-! Masas en la escala de las filas para cualquier contraejemplo marcado. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Localization.Drift Exact Stationary

theorem sized {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Marked Short.answer μ) :
    Sized μ := by
  have E := Enclose.verified_residuals.narrow.toTables.arc.enclosure
  have x := abs_lt.mp E.2.2.1
  have y := abs_lt.mp E.2.2.2
  have f := total h.feasible
  rw [h.mass,Enclose.verified_residuals.answer_eq] at f
  refine ⟨h.feasible,?_,?_⟩
  · rw [recenter (mem_ae_iff.mpr h.feasible.1),h.mass,Enclose.verified_residuals.answer_eq]
    unfold printed at x
    norm_num [R,C,principal]
    constructor <;> linarith only [x.1,x.2]
  · unfold printedSq at y
    norm_num [R,C,remainder]
    constructor <;> linarith only [y.1,y.2,f]

end Ruler170.Focus
open Ruler170.Focus
#check @sized
#print axioms sized
