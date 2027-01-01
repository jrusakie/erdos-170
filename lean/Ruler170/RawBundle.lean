module

public import Ruler170.RawDigits

/-! Aritmética en la variable exterior con control de la suma de módulos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open Jets (sumAbs sumAbs_pos sumAbs_add sumAbs_mul)

structure Bundle where
  row : Vec
  bits : ℤ
  cost : ℤ
  eq : encode row = bits
  norm : sumAbs row ≤ cost

namespace Bundle

def literal (p : Vec) : Bundle := ⟨p,encode p,sumAbs p,rfl,le_rfl⟩
def int (a : ℤ) := literal [a]
def variableT := literal [0,1]
instance : Zero Bundle := ⟨literal []⟩
instance : Add Bundle := ⟨fun u v ↦
  ⟨Enclose.add u.row v.row,u.bits+v.bits,u.cost+v.cost,
    by rw [encode_add,u.eq,v.eq],(sumAbs_add _ _).trans (add_le_add u.norm v.norm)⟩⟩
instance : Neg Bundle := ⟨fun u ↦
  ⟨Enclose.mul (-1) u.row,-u.bits,u.cost,
    by rw [encode_mul,u.eq,neg_one_mul],by rw [sumAbs_mul,abs_neg,abs_one,one_mul]; exact u.norm⟩⟩
instance : Mul Bundle := ⟨fun u v ↦
  ⟨product u.row v.row,u.bits*v.bits,u.cost*v.cost,
    by rw [(encode_product ..).1,u.eq,v.eq],(encode_product ..).2.trans
      (mul_le_mul u.norm v.norm (sumAbs_pos _) ((sumAbs_pos _).trans u.norm))⟩⟩

def interp (t : ℝ) : Meaning Bundle where
  read u := Enclose.eval u.row t
  nil := rfl
  add u v := Enclose.eval_add _ _ _
  mul u v := product_eval _ _ _
  neg u := by
    change Enclose.eval (Enclose.mul (-1) u.row) t = _
    rw [Enclose.eval_mul,Int.cast_neg,Int.cast_one,neg_one_mul]

theorem literal_eq (t : ℝ) (p : Vec) : (interp t).read (literal p) = Enclose.eval p t := rfl

theorem int_eq (t : ℝ) (a : ℤ) : (interp t).read (int a) = (a:ℝ) := by
  simp [int,literal_eq,Enclose.eval]

theorem variable_eq (t : ℝ) : (interp t).read variableT = t := by
  simp [variableT,literal_eq,Enclose.eval]

def test (u : Bundle) (p : Vec) :=
  decide (u.bits = encode p ∧ u.cost + sumAbs p < radix)

theorem agree {u : Bundle} {p : Vec} (e : u.test p = true) (t : ℝ) :
    (interp t).read u = Enclose.eval p t := by
  obtain ⟨a,b⟩ := (show u.bits = encode p ∧ u.cost + sumAbs p < radix from of_decide_eq_true e)
  have f : encode (Enclose.add u.row (Enclose.mul (-1) p)) = 0 := by
    rw [encode_add,encode_mul,u.eq,a,neg_one_mul,add_neg_cancel]
  have h : sumAbs (Enclose.add u.row (Enclose.mul (-1) p)) < radix := by
    apply (sumAbs_add ..).trans_lt
    rw [sumAbs_mul,abs_neg,abs_one,one_mul]
    exact (add_le_add u.norm le_rfl).trans_lt b
  have C := decode f h t
  rw [Enclose.eval_add,Enclose.eval_mul,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at C
  exact sub_eq_zero.mp C

end Bundle

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Bundle.agree
#check @RawPrice.Bundle.int_eq
#check @RawPrice.Bundle.variable_eq
#print axioms RawPrice.Bundle.agree
#print axioms RawPrice.Bundle.int_eq
#print axioms RawPrice.Bundle.variable_eq
