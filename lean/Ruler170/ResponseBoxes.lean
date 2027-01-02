module

public import Ruler170.ResponseInput
public import Ruler170.TraceTailBoxes

/-! Cotas puntuales de la misma tabla, incluidos los dos extremos de cada caja. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem y1 : yData.check knot (39*10^43) ⟨-6000000,0⟩ 0 = true := by decide +kernel
theorem y2 : yData.check (39*10^43) (50*10^43) ⟨-100000,3000000⟩ 0 = true := by decide +kernel
theorem y3 : yData.check (50*10^43) (60*10^43) ⟨-100000,4900000⟩ 1 = true := by decide +kernel
theorem y4 : yData.check (60*10^43) (80*10^43) ⟨-100000,5400000⟩ 2 = true := by decide +kernel
theorem y5 : yData.check (80*10^43) (90*10^43) ⟨-100000,4500000⟩ 0 = true := by decide +kernel
theorem y6 : yData.check (90*10^43) B ⟨-100000,3000000⟩ 0 = true := by decide +kernel

theorem in_panel {l r : ℕ} {a b : ℤ} {n : ℕ}
    (p : yData.check l r ⟨a,b⟩ n = true) (h : b₀ ≤ edge l ∧ edge r ≤ 1) :
    ∀ x ∈ Icc (edge l) (edge r), yData.val x ∈ Icc ((a:ℝ)/1000000) ((b:ℝ)/1000000) :=
  fun x e ↦ from_box (Data.cert y_ok p x ⟨h.1.trans e.1,e.2.trans h.2⟩ e)

theorem y_boxes : Solution.TrialBoxes yData.val := by
  constructor
  · have c := in_panel y1 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c
  · have c := in_panel y2 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c
  · have c := in_panel y3 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c
  · have c := in_panel y4 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c
  · have c := in_panel y5 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c
  · have c := in_panel y6 (by norm_num [edge,knot,B,b₀])
    norm_num [edge,B,knot,b₀] at c ⊢
    exact c

end Ruler170.Enclose
#check Ruler170.Enclose.y_boxes
#print axioms Ruler170.Enclose.y_boxes
