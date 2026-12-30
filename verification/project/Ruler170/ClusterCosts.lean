module

public import Ruler170.ClusterSquares

/-!
# Four estimates on disjoint parts of the cluster identity

The signs of the shift and of the two coupling terms are free.
The branch of zero variance has no denominator involving the variance.
-/

@[expose] public section
open Real
noncomputable section

namespace Ruler170.Cluster

def Inputs (v β q x y core ell force form : ℝ) : Prop :=
  if v = 0 then
    2.22255*β^2 ≤ core ∧ ell = 0 ∧ |force| ≤ 22.747*√q ∧
    0.041*q+x+0.25*y ≤ form
  else
    let p := row v
    p.m v*v - 59*|β| *v + 2.21*β^2 - 3.7*|β| *√v*√q ≤ core ∧
    |ell| ≤ √(0.063032*p.j v)*√v*√q ∧ |force| ≤ 24.5*√q ∧
    0.040958*q+x+0.25*y-p.h v ≤ form

def grant (v β : ℝ) : ℝ := if v = 0 then 1.906*β^2 else pay v*v

theorem payout {v β q x y core ell force form : ℝ}
    (l : 0 ≤ v) (r : v ≤ 0.0000163) (a : |β| ≤ 0.006212) (z : 0 ≤ q)
    (I : Inputs v β q x y core ell force form) :
    grant v β+(0.041-0.0158)*q+x+0.25*y ≤ core+ell+β^2*force+form := by
  by_cases e : v = 0
  · rw [Inputs,ite_eq_left e] at I
    rw [grant,ite_eq_left e]
    obtain ⟨C,E,F,Q⟩ := I
    have d := zero_square (abs_nonneg _) a z
    rw [sq_abs] at d
    linarith only [C,E,Q,d,mul_le_mul_of_nonneg_left (abs_le.mp F).1 (sq_nonneg β)]
  rw [Inputs,ite_eq_right e] at I
  rw [grant,ite_eq_right e]
  obtain ⟨C,E,F,Q⟩ := I
  obtain ⟨h,b,H⟩ := checked v l r
  have K := square (abs_nonneg _) a l r z h b
  rw [sq_abs] at K
  unfold Row.slack at H
  linarith only [C,(abs_le.mp E).1,
    mul_le_mul_of_nonneg_left (abs_le.mp F).1 (sq_nonneg β), Q,K,H]

end Ruler170.Cluster
#print axioms Ruler170.Cluster.payout
