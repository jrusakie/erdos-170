module

public import Ruler170.NearShape

/-! Lectura exacta de cada término polinómico en una celda de la partición móvil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


open Jets RawPrice.Bundle

def gate (c : Prop) [Decidable c] (n : ℤ) (p : Vec) : Row Bundle :=
  if c then (fixedRow p).scale (int n) else .nil

def factorN : ℤ := denom^2

theorem gate_read (c : Prop) [Decidable c] (n : ℤ) (p : Vec) (t x : ℝ) :
    (interp t).val (gate c n p) x =
      factorN * (if c then (n:ℝ)/denom * ev p x else 0) := by
  by_cases a : c
  · rw [gate,ite_eq_left a,Meaning.val_scale,fixed_read,int_eq,ite_eq_left a]
    norm_num [factorN,denom,ev]
    ring
  simp only [gate,ite_eq_right a,Meaning.val_nil,mul_zero]

def startR (w : Segment) := gate (0 < w.i) baseN downRow

def leftR (s : Setup) (w : Segment) :=
  (gate (0 < w.j) (levelN s.high) downRow).opposite.join
    ((shiftRow (-variableT) (s.f.piece w.j)).scale (-literal expRow))

def rightR (s : Setup) (w : Segment) :=
  (gate (w.k < 4) (tipN s.high) upRow).join
    ((shiftRow variableT (s.g.piece w.k)).scale (-literal expRow))

def arrowR (s : Setup) (w : Segment) :=
  ((fixedRow (s.u.piece w.i)).scale (int 43437619575000)).join
    ((fixedRow (s.v.piece w.i)).scale (int (-8494467828000)))

theorem side_read (s : Setup) {w : Segment} {t x : ℝ} (a : HoldsAt x w.i)
    (b : HoldsAt (x-t) w.j) (c : HoldsAt (x+t) w.k) :
    (interp t).val (startR w) x = factorN * start x ∧
    (interp t).val (leftR s w) x = factorN * left s t x ∧
    (interp t).val (rightR s w) x = factorN * right s t x ∧
    (interp t).val (arrowR s w) x = factorN * arrow s x := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [startR,start,gate_read,(steps a).1]
  · rw [leftR,Meaning.val_join,Meaning.val_opp,gate_read,Meaning.val_scale,shift_read,
      Meaning.neg,Meaning.neg,variable_eq,literal_eq,← sub_eq_add_neg,left]
    simp only [(steps b).1,(piece_eval b s.f s.u).1]
    by_cases h : 0 < w.j <;> norm_num [h,ev,factorN,denom] <;> ring
  · rw [rightR,Meaning.val_join,gate_read,Meaning.val_scale,shift_read,Meaning.neg,
      variable_eq,literal_eq,right]
    simp only [(steps c).2,(piece_eval c s.g s.u).1]
    by_cases h : w.k < 4 <;> norm_num [h,ev,factorN,denom] <;> ring
  simp only [arrowR,Meaning.val_join,Meaning.val_scale,fixed_read,int_eq,arrow,project,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,(piece_eval a s.f s.u).2,(piece_eval a s.g s.v).2]
  norm_num [ev,factorN,denom]
  ring

def form (s : Setup) (w : Segment) (j : Kind) :=
  let z := leftR s w
  let y := rightR s w
  let a := (startR w).join z
  let q := arrowR s w
  match j with
  | .norm => let r := (a.join y).join q.opposite
             r.times r
  | .both => (a.times a).join (y.times y)
  | .axis => q.times (z.join y)

theorem form_read (s : Setup) (j : Kind) {w : Segment} {t x : ℝ} (a : HoldsAt x w.i)
    (b : HoldsAt (x-t) w.j) (c : HoldsAt (x+t) w.k) :
    (interp t).val (form s w j) x = (factorN:ℝ)^2 * density s t x j := by
  obtain ⟨A,B,C,D⟩ := side_read s a b c
  cases j <;> simp only [form,Meaning.val_join,Meaning.val_times,Meaning.val_opp,A,B,C,D,
    density,base] <;> ring

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.side_read
#check @NearPrice.form_read
#print axioms NearPrice.side_read
#print axioms NearPrice.form_read
