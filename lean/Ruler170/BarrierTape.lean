module

public import Ruler170.BarrierScale

/-!
# Junctions of the differential majorant

The carried integer is a bound on the preceding right trace. All
checks at the next left trace go in the direction of an upward jump.
The final trace of a panel is tested against the sum of its coefficients.
-/

@[expose] public section
open Ruler170.Enclose Ruler170.Exact.Short
namespace Ruler170.Barrier

structure Part where
  stop : ℤ
  z : List ℤ

def credit : List Part → ℤ
  | [] => 0
  | [p] => p.z.sum
  | _::q::ps => credit (q::ps)

def pieces (u v : Panel) (r out : ℤ) : ℤ → ℤ → List Part → Bool
  | i,c,[] => decide (i = unit ∧ c ≤ out)
  | i,c,p::ps =>
    decide (i ≤ p.stop ∧ p.stop ≤ unit ∧ c ≤ (trace p.z i).l) &&
      checks u v r i p.stop p.z &&
      pieces u v r out p.stop (trace p.z p.stop).r ps

def scan (r : ℤ) : ℤ → List Panel → List Panel → List (List Part) → Bool
  | c,[],[],[] => decide (c ≤ 0)
  | c,u::us,v::vs,ps::qs =>
    decide (u.l = v.l ∧ u.r = v.r) &&
      pieces u v r (credit ps) (-unit) c ps &&
      scan r (credit ps) us vs qs
  | _,_,_,_ => false

def initial : ℤ := -88277968 * 10^16

def accepted (r : ℤ) (rows : List (List Part)) :=
  scan r initial forward.rows slope.rows rows

theorem pieces_cons {u v : Panel} {r out i c : ℤ} {p : Part} {ps : List Part}
    (h : pieces u v r out i c (p::ps) = true) :
    (i ≤ p.stop ∧ p.stop ≤ unit ∧ c ≤ (trace p.z i).l) ∧
    checks u v r i p.stop p.z = true ∧
    pieces u v r out p.stop (trace p.z p.stop).r ps = true := by
  simpa only [pieces,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem scan_cons {u v : Panel} {us vs : List Panel} {r c : ℤ} {ps : List Part}
    {qs : List (List Part)} (h : scan r c (u::us) (v::vs) (ps::qs) = true) :
    (u.l = v.l ∧ u.r = v.r) ∧ pieces u v r (credit ps) (-unit) c ps = true ∧
      scan r (credit ps) us vs qs = true := by
  simpa only [scan,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

end Ruler170.Barrier

open Ruler170.Barrier
#print axioms pieces_cons
#print axioms scan_cons
