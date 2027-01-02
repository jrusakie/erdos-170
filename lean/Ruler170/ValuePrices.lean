module

public import Ruler170.ValueResult

/-! Criterio mediante tres normas y una cota sobre la deuda centrada. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front

def available (u : Front) (k : Tilt) :=
  u.constant k - read u.shape (u.debt k) - negative (u.debt k) / u.A

structure Charges (u : Front) {k : Tilt} (p : Profiles k) (l a f : ℝ) : Prop where
  ell : Shares.power (contours p u.b u.loL u.hiL) ≤ l^2
  center : Shares.power (contours p u.b u.loA u.hiA) ≤ a^2
  force : Shares.power (contours p u.b u.loF u.hiF) ≤ f^2

variable {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    {l a f price : ℝ}

theorem Charges.bill (d : Domain B u) (h : u.Charges p l a f)
    (nl : 0 ≤ l) (na : 0 ≤ a) (nf : 0 ≤ f)
    (pay : 5.70 * fee u.V * u.V + price + (l+|u.β| * a+u.β^2*f)^2/(4*u.budget) ≤
      u.available k) : Bill u p price := by
  have E : Charge p u.b (u.ell k) l :=
    .basic nl (Or.inr ⟨u.pairL,(u.ell_eq k d.even d.mass).symm,h.ell⟩)
  have C : Charge p u.b (u.pairA.charge u.b k) a :=
    .basic na (Or.inr ⟨u.pairA,rfl,h.center⟩)
  have F : Charge p u.b (u.force k) f :=
    .basic nf (Or.inr ⟨u.pairF,(u.force_eq k d.even).symm,h.force⟩)
  have M := (E.plus (C.mul u.β)).plus (F.mul (u.β^2))
  rw [abs_of_nonneg (sq_nonneg u.β)] at M
  refine ⟨_,_,M,?_⟩
  have eq : u.linear k - (u.ell k + u.β • u.pairA.charge u.b k + u.β^2 • u.force k) =
      u.debt k := by unfold linear debt; abel
  rw [eq,lower_iff (show 0 < u.A from lt_of_lt_of_le (by norm_num) d.A.1)]
  unfold available at pay
  linarith only [pay]

theorem Charges.sufficient (d : Domain B u) (h : u.Charges p l a f)
    (nl : 0 ≤ l) (na : 0 ≤ a) (nf : 0 ≤ f)
    (pay : 5.70 * fee u.V * u.V + price + (l+|u.β| * a+u.β^2*f)^2/0.066368 ≤
      u.available k) : Bill u p price := by
  apply h.bill d nl na nf
  refine le_trans (add_le_add le_rfl ?_) pay
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [d.budget])

end Front

end Ruler170.Affine
open Ruler170.Affine
#check @Front.Charges.mk
#check @Front.Charges.bill
#check @Front.Charges.sufficient
#print axioms Front.Charges.bill
#print axioms Front.Charges.sufficient
