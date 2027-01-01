module

public import Ruler170.SmoothEnvelope

/-! Las cuatro tablas de la ley pagan también el cambio por la anchura del filtro. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Law (frontO frontI backO backI)
open Stationary Stationary.Solution

theorem verify {n : ℤ} (v : |Gap.Curve.coeff n| ≤ 0.006212)
    {q r : Spline.Data} {j k : Law.Trio} (c : Law.Bounds j k)
    (l : Law.Proof (frontO n) (backO n) q j 14) (t : Law.Proof (frontI n) (backI n) r k 10)
    (b : Spline.Bounded q rowO) (w : Spline.Bounded r rowI) :
    Moves (basis (Gap.Curve.coeff n)) := by
  apply Data.moves (q := q) (r := r) (j := j) (k := k)
  refine ⟨basis_knot _,Gap.basis_ends _,?_,c,l.transfer _ ?_ ?_,t.transfer _ ?_ ?_,curves b w⟩
  all_goals
    have E := verified_residuals.narrow.toTables
    obtain ⟨a,b₁,h,o,S⟩ := E.arc.solve
    obtain ⟨g,P⟩ := (E.variation S.1).exists
    have u := v.trans (by norm_num : (0.006212:ℝ) ≤ 1)
    rw [basis,basis_exists.choose_spec S P]
  · change |h b₁ + Gap.Curve.coeff n*g b₁| ≤ _
    rw [S.1.boundary,zero_add,abs_mul]
    exact (mul_le_mul v (S.p_top P b₁) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro x hx
    rw [Law.frontO_eq]
    exact (Law.left_front S P u hx).trans (by norm_num)
  · intro x hx
    rw [Law.backO_eq n (zero_le_one.trans hx.1)]
    exact (Law.left_back S P (v.trans (by norm_num)) hx).trans (by norm_num)
  · intro x hx
    rw [Law.frontI_eq]
    exact (Law.right_front S P u hx).trans (by norm_num)
  intro x hx
  rw [Law.backI_eq n (zero_le_one.trans hx.1)]
  exact (Law.right_back S P u hx.1).trans (by norm_num)

theorem low : Moves (basis (-0.004679)) := by
  rw [show (-0.004679:ℝ) = Gap.Curve.coeff (-46790) by norm_num [Gap.Curve.coeff]]
  refine verify (j := Law.LowO.jump) (k := Law.LowI.jump) (by norm_num [Gap.Curve.coeff]) ?_
    ⟨Law.LowO.Front.certified,Law.LowO.Back.certified,Law.LowO.bounded⟩
    ⟨Law.LowI.Front.certified,Law.LowI.Back.certified,Law.LowI.bounded⟩ boundLowO boundLowI
  constructor <;> norm_num [Spline.coef,Law.LowO.jump,Law.LowI.jump]

theorem high : Moves (basis 0.006212) := by
  rw [show (0.006212:ℝ) = Gap.Curve.coeff 62120 by norm_num [Gap.Curve.coeff]]
  refine verify (j := Law.HighO.jump) (k := Law.HighI.jump) (by norm_num [Gap.Curve.coeff]) ?_
    ⟨Law.HighO.Front.certified,Law.HighO.Back.certified,Law.HighO.bounded⟩
    ⟨Law.HighI.Front.certified,Law.HighI.Back.certified,Law.HighI.bounded⟩ boundHighO boundHighI
  constructor <;> norm_num [Spline.coef,Law.HighO.jump,Law.HighI.jump]

theorem fixed {k : Tilt} (p : Profiles k) (v : p.Even) (h : LightProfile p)
    (e : Edges fun a ↦ Raw (basis a)) (m : Edges fun a ↦ Extra.Near (basis a) p) :
    Extra.Fixed p :=
  ⟨⟨split (by rw [← knot_eq]; exact (basis_knot _).2) p v h e.1 low,m.1⟩,
   ⟨split (by rw [← knot_eq]; exact (basis_knot _).2) p v h e.2 high,m.2⟩⟩

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.low
#check @Smooth.high
#check @Smooth.fixed
#print axioms Smooth.low
#print axioms Smooth.high
#print axioms Smooth.fixed
