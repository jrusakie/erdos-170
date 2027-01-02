module

public import Ruler170.RawAntiderivative

/-! Una fila en posición para cada elección de las tres piezas en x y x ± t. -/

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

open RawPrice.Bundle

def shiftRow (v : Bundle) : Vec → Row Bundle
  | [] => .nil
  | a::w =>
    let q := shiftRow v w
    (.cons (int a) q : Row Bundle) + q.scale v

theorem shift_read (t x : ℝ) (v : Bundle) (p : Vec) :
    (interp t).val (shiftRow v p) x = Enclose.eval p (x+(interp t).read v) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [shiftRow,show ∀ u v : Row Bundle, u+v = u.join v from fun _ _ ↦ rfl,
      Meaning.val_join,Meaning.val_scale,Meaning.val_cons,int_eq,ih,Enclose.eval]
    ring

def fixedRow : Vec → Row Bundle
  | [] => .nil
  | a::p => .cons (int a) (fixedRow p)

theorem fixed_read (t x : ℝ) (p : Vec) :
    (interp t).val (fixedRow p) x = Enclose.eval p x := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [fixedRow,Meaning.val_cons,int_eq,ih,Enclose.eval]

structure Setup where
  high : Bool
  f : Shape
  g : Shape
  u : Triple
  v : Triple

def Setup.target (s : Setup) := residual s.high s.f.val s.g.val s.u.val s.v.val

def Shape.piece (s : Shape) : ℕ → Vec
  | 0 => s.a
  | 1 => s.b
  | 2 => s.c
  | 3 => s.d
  | _ => s.e

def Triple.piece (s : Triple) : ℕ → Vec
  | 1 => s.a
  | 2 => s.b
  | 3 => s.c
  | _ => []

structure Segment where
  i : ℕ
  j : ℕ
  k : ℕ

def unitDen : ℤ := 30*denom

def Segment.row (w : Segment) (s : Setup) : Row Bundle :=
  ((fixedRow (s.f.piece w.i)).join (fixedRow (s.g.piece w.i))).scale (int 30) +
    ((shiftRow (-variableT) (s.f.piece w.j)).join
      (shiftRow variableT (s.g.piece w.k))).scale (int (-2)*literal qrow) +
    (fixedRow (s.u.piece w.i)).scale (int (-3)*literal (srow s.high)) +
    (fixedRow (s.v.piece w.i)).scale (int (-30)*literal (yrow s.high))

theorem Segment.read (w : Segment) (s : Setup) (t x : ℝ)
    (a : s.f.val x = ev (s.f.piece w.i) x) (b : s.g.val x = ev (s.g.piece w.i) x)
    (c : s.f.val (x-t) = ev (s.f.piece w.j) (x-t))
    (d : s.g.val (x+t) = ev (s.g.piece w.k) (x+t))
    (e : s.u.val x = ev (s.u.piece w.i) x) (f : s.v.val x = ev (s.v.piece w.i) x) :
    (interp t).val (w.row s) x = unitDen * s.target t x := by
  simp only [row,show ∀ u v : Row Bundle, u+v = u.join v from fun _ _ ↦ rfl,
    Meaning.val_join,Meaning.val_scale,fixed_read,shift_read,Meaning.neg,Meaning.mul,
    variable_eq,int_eq,literal_eq,Setup.target,residual,move,project,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_eq_add_neg,a,b,c,d,e,f]
  norm_num [unitDen,ev,denom,first,last,decay]
  ring

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.shift_read
#check @RawPrice.fixed_read
#check @RawPrice.Segment.read
#print axioms RawPrice.shift_read
#print axioms RawPrice.fixed_read
#print axioms RawPrice.Segment.read
