module

public import Ruler170.LawLowOFront
public import Ruler170.LawLowOBack
public import Ruler170.LawLowIFront
public import Ruler170.LawLowIBack
public import Ruler170.LawHighOFront
public import Ruler170.LawHighOBack
public import Ruler170.LawHighIFront
public import Ruler170.LawHighIBack

/-! Tablas y coste de la ley para los dos valores extremos de β. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

theorem low_tables : Tables (-0.004679) := by
  rw [show (-0.004679:ℝ) = Gap.Curve.coeff (-46790) by norm_num [Gap.Curve.coeff]]
  refine make_tables (q := LowO.table) (r := LowI.table) (j := LowO.jump) (k := LowI.jump)
    (by norm_num [Gap.Curve.coeff]) ?_
    ⟨LowO.Front.certified,LowO.Back.certified,LowO.bounded⟩
    ⟨LowI.Front.certified,LowI.Back.certified,LowI.bounded⟩
  constructor <;> norm_num [Spline.coef,LowO.jump,LowI.jump]

theorem high_tables : Tables 0.006212 := by
  rw [show (0.006212:ℝ) = Gap.Curve.coeff (62120) by norm_num [Gap.Curve.coeff]]
  refine make_tables (q := HighO.table) (r := HighI.table) (j := HighO.jump) (k := HighI.jump)
    (by norm_num [Gap.Curve.coeff]) ?_
    ⟨HighO.Front.certified,HighO.Back.certified,HighO.bounded⟩
    ⟨HighI.Front.certified,HighI.Back.certified,HighI.bounded⟩
  constructor <;> norm_num [Spline.coef,HighO.jump,HighI.jump]

theorem laws {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even) (h : Light k) (t : u.V ≤ 0.00001622)
    (m : Ready k u.V) : Edges fun a ↦ LawBound (atBeta u a) p :=
  from_tables d p v h t m ⟨low_tables,high_tables⟩

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.low_tables
#check @Law.high_tables
#check @Law.laws
#print axioms Law.low_tables
#print axioms Law.high_tables
#print axioms Law.laws
