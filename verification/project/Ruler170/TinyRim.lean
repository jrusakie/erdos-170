module

public import Ruler170.TinySheet

/-! La raíz cuadrada del término oscilante se paga con dos signos polinómicos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

theorem tower_re (p : List ℤ) {Z : ℕ} (h : 0 < (Z:ℝ)) (x : ℝ) :
    let w := tower Z p
    Rep ((Z/x:ℝ)^2) (X*w.b) (-w.d*(Strip.edge (handle x) p).re) := by
  obtain ⟨_,A,B,_,K,L⟩ := tower_value p h (Z/x) rfl
  have E := congrArg Complex.re L
  simp [phasor,Complex.mul_re,Complex.mul_im] at E
  have H := (rep_X _).times K
  convert H using 1
  linarith only [E]

structure Rim where
  cost : List ℤ
  diff : List ℤ

namespace Rim
variable (r : Rim) (p : Sheet) (Z : ℕ) (s k : ℤ)
def left := tower Z (jet p.left)
def right := tower Z (jet p.right)

def valid :=
  decide ((left p Z).d = (right p Z).d) &&
  equal (C s*(C ((Z:ℤ)^4)*(X*(left p Z).b) -
    C (k*p.d*(left p Z).d)*(X*X))) (code r.cost) &&
  equal (code r.cost * code r.cost - C ((Z:ℤ)^8)*(right p Z).energy) (code r.diff)

def pos :=
  certify ⟨0,1⟩ ⟨1,1⟩ r.cost && certify ⟨0,1⟩ ⟨1,1⟩ r.diff

theorem bound (q : r.valid p Z s k = true) (b : r.pos = true)
    (h : 0 < (Z:ℝ)) {x : ℝ} (u : (Z:ℝ) ≤ x) :
    (x^4*‖Strip.edge (handle x) (jet p.right)‖) ≤
      (s:ℝ)*(x^4*(-(Strip.edge (handle x) (jet p.left)).re)-k*p.d) := by
  simp only [valid,left,right,Bool.and_eq_true] at q
  obtain ⟨⟨D,G⟩,U⟩ := q
  let t := ((Z:ℝ)/x)^2
  have a := h.trans_le u
  have I : t ∈ Icc (End.point ⟨0,1⟩) (End.point ⟨1,1⟩) := by
    simpa only [Set.mem_Icc,End.point,Int.cast_zero,Int.cast_one,zero_div,div_one] using
      And.intro (sq_nonneg ((Z:ℝ)/x)) (pow_le_one₀ (div_nonneg h.le a.le) ((div_le_one a).mpr u) : ((Z:ℝ)/x)^2 ≤ 1)
  rw [pos,Bool.and_eq_true] at b
  have V := certify_ok b.1 I
  have T := certify_ok b.2 I
  obtain ⟨P,F⟩ := tower_energy (jet p.right) h x
  have H := ((rep_C t s).times (((rep_C t ((Z:ℤ)^4)).times (tower_re (jet p.left) h x)).minus
    ((rep_C t (k*p.d*(tower Z (jet p.left)).d)).times ((rep_X t).times (rep_X t))))).eq (rep t r.cost) G
  have J := (((rep t r.cost).times (rep t r.cost)).minus
    ((rep_C t ((Z:ℤ)^8)).times F)).eq (rep t r.diff) U
  rw [← J] at T
  push_cast at T
  have B : (Z:ℝ)^4*((tower Z (jet p.right)).d:ℝ)*‖Strip.edge (handle x) (jet p.right)‖ ≤
      eval r.cost t := by
    apply le_of_sq_le_sq _ V
    linarith only [T]
  rw [← H,of_decide_eq_true D] at B
  push_cast at B
  unfold t at B
  field_simp at B
  linarith only [B]
end Rim

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.tower_re
#check @Ruler170.FinitePoly.Tiny.Rim.bound
#print axioms Ruler170.FinitePoly.Tiny.tower_re
#print axioms Ruler170.FinitePoly.Tiny.Rim.bound
