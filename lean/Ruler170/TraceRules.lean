module

public import Ruler170.TraceTriangles

/-!
# Adding and scaling diagonal and anti-diagonal profiles
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def Finite (F : ℝ → ℝ → ℝ) :=
  ∀ u v : ℝ, Integrable (Function.uncurry F)
    ((volume.restrict (bin u)).prod (volume.restrict (bin v)))

variable {F G : ℝ → ℝ → ℝ}

theorem finite {f : ℝ → ℝ} {a b : ℝ × ℝ → ℝ} (p : Good f) (q : Measurable a)
    (r : Continuous b) : Finite (fun x y ↦ f (a (x,y)) * b (x,y)) := by
  intro u v
  obtain ⟨C,c⟩ := p.bdd
  have E := box_int r (u-dx/2) (u+dx/2) (v-dx/2) (v+dx/2)
  exact E.bdd_mul (c := C) (p.meas.comp q).aestronglyMeasurable
    (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c (a z)))

theorem Finite.add (a : Finite F) (b : Finite G) : Finite (fun x y ↦ F x y + G x y) :=
  fun u v ↦ (a u v).add (b u v)

theorem Finite.scale (a : Finite F) (t : ℝ) : Finite (fun x y ↦ t * F x y) :=
  fun u v ↦ (a u v).const_mul t

theorem Finite.integral (a : Finite F) (u v : ℝ) :
    rectangle u v F = ∫ z : ℝ × ℝ, F z.1 z.2
      ∂(volume.restrict (bin u)).prod (volume.restrict (bin v)) :=
  (integral_prod _ (a u v)).symm

theorem rect_add (a : Finite F) (b : Finite G) (i j : Cell) :
    rect i j (fun x y ↦ F x y + G x y) = rect i j F + rect i j G := by
  rw [rect_formula,rect_formula,rect_formula,(a.add b).integral,a.integral,b.integral,
    ← add_div]
  congr 1
  exact integral_add (a _ _) (b _ _)

theorem rect_scale (F : ℝ → ℝ → ℝ) (t : ℝ) (i j : Cell) :
    rect i j (fun x y ↦ t * F x y) = t * rect i j F := by
  simp only [rect_formula,rectangle,integral_const_mul,mul_div_assoc]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.rect_add
