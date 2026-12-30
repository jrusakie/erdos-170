module

public import Ruler170.GapPolynomialDrop

/-! Pruebas enteras de las cotas unidimensionales, con reserva para el redondeo de Bernstein. -/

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

open Exact.Short

def accepts (p : List ℤ) (h : ℕ) (u : ℤ) : Bool :=
  decide (p.length ≤ 20) && Jets.check p h (u-10^15)

theorem accepts_ok {p : List ℤ} {h : ℕ} {u : ℤ} {r c : ℝ} (a : accepts p h u = true)
    (b : edge h = r) (d : r ≤ 2) (e : (u:ℝ) = c*10^30) : Cap p r c := by
  simp only [accepts,Bool.and_eq_true] at a
  obtain ⟨len,chk⟩ := a
  intro x hx
  have H := Jets.check_ok (b.trans_le d) chk (b.symm ▸ hx)
  have L := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (of_decide_eq_true len)
  push_cast at H
  rw [pol,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^30),div_le_iff₀ (by norm_num)]
  linarith only [H,L,e]

def first (p : List ℤ) := p.headD 0

theorem at_zero (p : List ℤ) : pol p 0 = (first p : ℝ) / 10^30 := by
  cases p with
  | nil => simp [pol,Jets.E,Jets.val,first]
  | cons a p => simp [pol,Jets.E_zero,first]

def checkDrop (p : List ℤ) : Bool :=
  accepts (Enclose.add p [10^29-first p,-7*10^26,684*10^28]) knot (10^29+5*10^23)

theorem drop_ok {p : List ℤ} (a : checkDrop p = true) :
    ∀ t ∈ Icc 0 b₀, 3.42*t^2-0.0007*t-0.0000005 ≤ pol p 0 - pol p t := by
  unfold checkDrop at a
  have H := accepts_ok a knot_eq (by norm_num [b₀]) (c := 0.1000005) (by norm_num)
  intro t ht
  have V := (abs_le.mp (H t ht)).2
  rw [at_zero,pol]
  unfold pol at V
  rw [Jets.E_add,Jets.E_eq [10^29-first p,-7*10^26,684*10^28]] at V
  norm_num [Jets.horner] at V
  linarith only [V]

def Piece.check (P : Piece) : Bool :=
  accepts P.d.tail.tail (16*10^43) (10*10^30) &&
  accepts P.n.tail.tail (16*10^43) (10*10^30) &&
  accepts P.r.tail.tail.tail (271*10^42) (20*10^30) &&
  accepts P.n.tail.tail.tail (16*10^43) (20*10^30) &&
  accepts P.h.tail.tail.tail (111*10^42) (12*10^30) &&
  decide (-66*10^26 ≤ first P.d.tail + first P.n.tail) &&
  decide (first P.r.tail + first P.n.tail = 0) &&
  decide (first P.h = 0) && decide (first P.h.tail = 0) &&
  decide (first P.r.tail.tail - first P.n.tail.tail ≤ 7*10^28) &&
  decide (first P.h.tail.tail ≤ 79*10^28) &&
  checkDrop P.r

theorem shape_ok {P : Piece} (w : P.check = true) : Shape P := by
  simp only [Piece.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at w
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := w
  refine ⟨accepts_ok a ?_ ?_ ?_, accepts_ok b ?_ ?_ ?_, accepts_ok c ?_ ?_ ?_,
    accepts_ok d ?_ ?_ ?_, accepts_ok e ?_ ?_ ?_, ?_,?_,?_,?_,?_,?_,drop_ok l⟩
  all_goals norm_num [edge,B,at_zero,h,i]
  · have H : -(66:ℝ)*10^26 ≤ (first P.d.tail:ℝ) + first P.n.tail := by exact_mod_cast f
    linarith only [H]
  · have H : (first P.r.tail:ℝ) + first P.n.tail = 0 := by exact_mod_cast g
    linarith only [H]
  · have H : (first P.r.tail.tail:ℝ) - first P.n.tail.tail ≤ 7*10^28 := by exact_mod_cast j
    linarith only [H]
  · have H : (first P.h.tail.tail:ℝ) ≤ 79*10^28 := by exact_mod_cast k
    linarith only [H]

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.accepts_ok
#check @Gap.Curve.drop_ok
#check @Gap.Curve.shape_ok
#print axioms Gap.Curve.accepts_ok
#print axioms Gap.Curve.drop_ok
#print axioms Gap.Curve.shape_ok
