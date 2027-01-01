module

public import Ruler170.FilterCenters

/-! Cuatro tests para todo el intervalo de solapamiento. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

namespace Panel

def Bounds (p : Panel) := ∀ x ∈ Icc (0:ℝ) 1,
  0 ≤ p.center x ∧ p.center x ≤ p.top x ∧
  p.error x ≤ p.edge x ∧ p.edge x + p.error x ≤ p.top x

theorem bounds (p : Panel) (s : p.Sound) {f g a b : Duo}
    (l : f.test (p.side-p.radiusCode) X = true)
    (u : g.test (p.ceiling-p.side-p.radiusCode) X = true)
    (m : a.test p.middle X = true)
    (n : b.test (p.ceiling-p.middle) X = true) : p.Bounds := by
  intro x hx
  have P : 0 < p.factor := mul_pos (by norm_num) s.pos
  have A := p.read_side s x
  have B := p.read_radius s x
  have T := p.read_ceiling s x
  have M := p.read_middle s x
  have H := rep_X x
  refine ⟨nonneg_of_mul_nonneg_right (a.ok m hx M H hx.1) P,?_,?_,?_⟩
  · exact le_of_mul_le_mul_left (sub_nonneg.mp (b.ok n hx (T.minus M) H hx.1)) P
  · exact le_of_mul_le_mul_left (sub_nonneg.mp (f.ok l hx (A.minus B) H hx.1)) P
  apply le_of_mul_le_mul_left _ P
  rw [mul_add]
  linarith only [g.ok u hx ((T.minus A).minus B) H hx.1]

theorem Bounds.nonneg {p : Panel} (v : p.Bounds) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ p.K x := by
  have H := (v x h).1.trans (v x h).2.1
  unfold top at H
  exact nonneg_of_mul_nonneg_right H (by linarith only [h.1,sq_nonneg (2-2*x)])

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.bounds
#check @Ruler170.FinitePoly.Panel.Bounds.nonneg
#print axioms Ruler170.FinitePoly.Panel.bounds
#print axioms Ruler170.FinitePoly.Panel.Bounds.nonneg
