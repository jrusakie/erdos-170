module

public import Ruler170.GapPolynomials

/-! Los dos extremos y el coeficiente central tienen norma a lo sumo tres como formas de evaluación. -/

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

namespace Curve

inductive Node where
  | left
  | center
  | right

def Node.atRow (i : Node) (f : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  match i with
  | .left => f (-0.004679)
  | .center => mid f (-0.004679) 0.006212
  | .right => f 0.006212

theorem Node.close (i : Node) {f g : ℝ → ℝ → ℝ} {e t : ℝ} (n : 0 ≤ e)
    (h : ∀ β : ℝ, |β| ≤ 0.01 → |f β t - g β t| ≤ e) :
    |i.atRow f t - i.atRow g t| ≤ 3*e := by
  have a := h (-0.004679) (by norm_num)
  have b := h 0.006212 (by norm_num)
  have c := h ((-0.004679+0.006212)/2) (by norm_num)
  cases i with
  | left => exact a.trans (by linarith only [n])
  | right => exact b.trans (by linarith only [n])
  | center =>
    rw [atRow,atRow,mid,mid,abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c]

structure Matches (i : Node) (P : Piece) : Prop where
  d : ∀ t ∈ Icc (0:ℝ) 0.16, |i.atRow headPlus t - pol P.d t| ≤ 0.0000002
  r : ∀ t ∈ Icc (0:ℝ) 0.271, |i.atRow positiveRow t - (pol P.r t + extra P.h t)| ≤ 0.0000002
  n : ∀ t ∈ Icc (0:ℝ) 0.16, |i.atRow negativeRow t - pol P.n t| ≤ 0.0000002

variable {i : Node} {P : Piece}

theorem Matches.plus (w : Matches i P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |i.atRow fixedD t - pol P.d t| ≤ 0.00000021 := by
  have E := i.close (f := fixedD) (g := headPlus) (t := t) (e := 8e-12)
    (by norm_num) (fun _ hb ↦ forward_table (hb.trans (by norm_num))
      ⟨ht.1,by linarith only [ht.2]⟩)
  exact (abs_sub_le _ _ _).trans ((add_le_add E (w.d t ht)).trans (by norm_num))

theorem Matches.front (w : Matches i P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.271) :
    |i.atRow centered t - (pol P.r t + extra P.h t)| ≤ 0.00000021 := by
  have E := i.close (f := centered) (g := positiveRow) (t := t) (e := 4e-11)
    (by norm_num) (fun _ hb ↦ positive_table hb ht)
  exact (abs_sub_le _ _ _).trans ((add_le_add E (w.r t ht)).trans (by norm_num))

theorem Matches.back (w : Matches i P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |i.atRow fixedD (-t) - (pol P.n t - i.atRow tailPrimitive 0)| ≤ 0.00000021 := by
  have E := i.close (f := fun β x ↦ fixedD β (-x))
    (g := fun β x ↦ negativeRow β x - tailPrimitive β 0) (t := t) (e := 5e-10)
    (by norm_num) (fun _ hb ↦ negative_table hb ht)
  have x : i.atRow (fun β x ↦ fixedD β (-x)) t = i.atRow fixedD (-t) := by cases i <;> rfl
  have y : i.atRow (fun β x ↦ negativeRow β x - tailPrimitive β 0) t =
      i.atRow negativeRow t - i.atRow tailPrimitive 0 := by
    cases i <;> simp only [Node.atRow,mid]
    ring
  rw [x,y,abs_le] at E
  rw [abs_le]
  constructor <;> linarith only [E,abs_le.mp (w.n t ht)]

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.Matches.plus
#check @Gap.Curve.Matches.front
#check @Gap.Curve.Matches.back
#print axioms Gap.Curve.Matches.plus
#print axioms Gap.Curve.Matches.front
#print axioms Gap.Curve.Matches.back
