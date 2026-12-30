module

public import Ruler170.CenterFits

/-! El paso de la aproximación interior al perfil cortado y centrado en b. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

def Link (u : Front) (f : Test) (q : Polygon.Nodes) :=
  ∀ x ≤ (1.16:ℝ), |f.val x - (Polygon.line q x - Polygon.line q u.b)| ≤ 0.0026

theorem Approximates.center {u : Front} {f : Test} {a n : ℤ} {q : Polygon.Nodes}
    (app : Approximates u.b f a q) (e : Polygon.Valid q n = true) (b : u.b ≤ 0.1602) :
    Link u (u.center f) q := by
  intro x hx
  by_cases k : u.b ≤ x
  · have m : x ∈ Icc u.b 1.2 := ⟨k,by linarith only [hx]⟩
    change |(Icc u.b 1.2).indicator (f - fixed (f.val u.b)).val x - _| ≤ _
    rw [indicator_of_mem m,sub_val]
    have h := app x ⟨k,hx⟩
    have r := app u.b ⟨le_rfl,k.trans hx⟩
    change |f.val x - f.val u.b - _| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp r]
  change |(Icc u.b 1.2).indicator (f - fixed (f.val u.b)).val x - _| ≤ _
  rw [indicator_of_notMem (show x ∉ Icc u.b 1.2 from fun m ↦ k m.1),zero_sub,abs_neg]
  exact ((Polygon.properties e).2 u.b b x (le_of_not_ge k)).trans (by norm_num)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem linked :
    Link u u.Z₁ Polygon.Low.nodes ∧ Link u u.X₁ Polygon.High.nodes :=
  ⟨(zeta_fit d).center Polygon.Low.valid (begin_bound d).2,
   (chi_fit d).center Polygon.High.valid (begin_bound d).2⟩

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Approximates.center
#check @Wide.linked
#print axioms Wide.Approximates.center
#print axioms Wide.linked
