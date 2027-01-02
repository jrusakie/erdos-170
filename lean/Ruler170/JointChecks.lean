module

public import Ruler170.JointPanels

/-! Control entero de energía y variación de los saltos para cada perfil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

def leftValue : List ℤ → ℤ
  | [] => 0
  | a::r => a - leftValue r

def nodes : ℤ → List Panel → List (ℕ × ℤ)
  | e,[] => [(B,-e)]
  | e,u::us => (u.l,leftValue u.z - e) :: nodes u.z.sum us

/-- El nudo B está fuera de los retardos y el nudo inicial, fuera de las sumas. -/
def toll (omitAt : ℕ) (u : ℕ × ℤ) := if u.1 = omitAt then (0 : ℤ) else |u.2|

def magnitude (z : List ℤ) : ℤ := (z.map abs).sum

def extent (p : Panel) := (p.r:ℤ)-p.l

def inspectPair (d m n j k : ℤ) (p : Panel) : Bool :=
  let v := magnitude (add [m*d] (mul n p.z)) * extent p
  let w := magnitude (Enclose.up p.z) * n
  let u := n*d*extent p
  decide (4*v^2 + w^2 ≤ j*u^2 ∧ w^2 ≤ k*u^2)

def test (T : Table) (m n j k : ℤ) (o : ℕ) (price : ℤ) : Bool :=
  chain knot T.rows && decide (0 < T.den ∧ 0 < n) &&
  T.rows.all (inspectPair T.den m n j k) &&
  decide (1000 * ((nodes 0 T.rows).map (toll o)).sum ≤ price*T.den)

def offsetNum : ℤ := 100*10^44
def offsetDen : ℤ := 11*156101782110329920343813586785035540358191931

def phi (r : ℤ) := joined dual yData (-10000) r 1100
def eta (r : ℤ) := joined forward slope 10000 r 10000

theorem offset_eq : (offsetNum:ℝ) / offsetDen = 1/centre/0.11 := by
  norm_num [offsetNum,offsetDen,centre]

theorem lag_top : test (phi 71) offsetNum offsetDen 740 740 B 1854 = true := by
  decide +kernel

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @offset_eq
#check @lag_top
#print axioms offset_eq
#print axioms lag_top
