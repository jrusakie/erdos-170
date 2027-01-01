module

public import Ruler170.PriceCenter

/-! Una sola cota del centro y otra de la fuerza para las dos tarifas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace


namespace Front.Charges

variable {B : Source} {u : Front} {k : Tilt} {p : Profiles k}

theorem broad (d : Domain B u) (n : 0 ≤ u.V) (h : u.V ≤ 0.00001622)
    (q : u.Charges p (0.075*√u.V) 0.13 25)
    (pay : flatTarget u.V u.β ≤ u.available k) :
    Bill u p (0.1*u.V) := by
  have b : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  exact q.sufficient d (by positivity) (by norm_num) (by norm_num)
    ((Price.center n h b).trans pay)

theorem narrow (d : Domain B u) (n : 0 ≤ u.V) (h : u.V ≤ Assembly.cut 20000)
    (q : u.Charges p (0.025*√u.V) 0.13 25)
    (pay : u.V/20 - 5831*|u.β| * u.V + 2.21*u.β^2 ≤ u.available k) :
    Bill u p (0.01*u.V) := by
  have b : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  exact q.tiny d n h (by positivity) (by norm_num) (by norm_num) le_rfl
    (by linarith only [b]) pay

end Front.Charges

namespace Price

def ell (v : ℝ) := if v ≤ Assembly.cut 20000 then 0.025*√v else 0.075*√v
def leakage (v : ℝ) := if v ≤ Assembly.cut 20000 then 0.01*v else 0.1*v
def minimum (v β : ℝ) := if v ≤ Assembly.cut 20000 then
  v/20 - 5831*|β| * v + 2.21*β^2 else flatTarget v β

theorem sufficient {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    (d : Domain B u) (h : u.V ∈ Ioc (0:ℝ) 0.00001622)
    (q : u.Charges p (ell u.V) 0.13 25)
    (pay : minimum u.V u.β ≤ u.available k) : Bill u p (leakage u.V) := by
  unfold minimum at pay
  unfold ell at q
  unfold leakage
  by_cases a : u.V ≤ Assembly.cut 20000
  · rw [ite_eq_left a] at pay q ⊢
    exact q.narrow d h.1.le a pay
  rw [ite_eq_right a] at pay q ⊢
  exact q.broad d h.1.le h.2 pay

end Price

end Ruler170.Affine
open Ruler170.Affine
#check @Front.Charges.broad
#check @Front.Charges.narrow
#check @Price.sufficient
#print axioms Front.Charges.broad
#print axioms Front.Charges.narrow
#print axioms Price.sufficient
