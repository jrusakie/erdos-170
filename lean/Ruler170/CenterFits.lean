module

public import Ruler170.CenterSamples
public import Ruler170.CenterBands

/-! Error uniforme de las dos poligonales sobre las funciones exactas. -/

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

def Approximates (b : ℝ) (f : Test) (a : ℤ) (q : Polygon.Nodes) :=
  ∀ t ∈ Icc b 1.16, |f.val t - (Polygon.coeff a + Polygon.line q t)| ≤ 0.0013

theorem close_line {x y z : ℝ} (h : |x - y| ≤ 8e-12) (g : |y-z| ≤ 0.00125) :
    |x-z| ≤ 0.0013 :=
  (abs_sub_le x y z).trans ((add_le_add h g).trans (by norm_num))

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem chi_fit : Approximates u.b u.cross Polygon.High.fixedTerm Polygon.High.nodes := by
  obtain ⟨w,S⟩ := d.stationary
  have P := Gap.slope_entry S d.variation
  have H := Gap.primal_entry S
  have b := begin_bound d
  have init (t : ℝ) (l : u.b ≤ t) (r : t ≤ 0.85) :
      |u.cross.val t - (Polygon.coeff Polygon.High.fixedTerm +
        Polygon.line Polygon.High.nodes t)| ≤ 0.0013 := by
    refine close_line (y := sample Polygon.high (1+t)) ?_
      (Polygon.on_high ⟨le_trans (by norm_num) (b.1.trans l),r⟩)
    rw [cross_eq d l,sample_high,abs_le]
    have e : t ≤ 1 := r.trans (by norm_num)
    constructor <;> linarith only [abs_le.mp (H.corr P e),abs_le.mp (P.corr H e)]
  intro t ht
  rcases le_total t 0.85 with r|r
  · exact init t ht.1 r
  have off (x : ℝ) (l : 0.85 ≤ x) : u.cross.val x = 0 := by
    have q : 1-u.b < x := by linarith only [b.1,l]
    rw [cross_eq d (show u.b ≤ x by linarith only [b.2,l]),
      Gap.far_zero H.actual P.actual q,Gap.far_zero P.actual H.actual q,add_zero,neg_zero]
  rw [Polygon.high_const r,off t r,← off 0.85 le_rfl]
  exact init _ (b.2.trans (by norm_num)) le_rfl

theorem zeta_fit : Approximates u.b u.zeta Polygon.Low.fixedTerm Polygon.Low.nodes := by
  obtain ⟨w,S⟩ := d.stationary
  have P := Gap.slope_entry S d.variation
  have H := Gap.primal_entry S
  have W := Gap.dual_entry S
  have Y := Gap.response_entry S d.variation
  have b := (begin_bound d).1
  intro t ht
  have h : t ≤ 2 := ht.2.trans (by norm_num)
  rw [zeta_eq d S ⟨(AtZero.start d).le.trans ht.1,ht.2⟩]
  rcases le_total t 0.85 with r|r
  · refine close_line (y := sample Polygon.low (1+t)) ?_
      (Polygon.on_low ⟨le_trans (by norm_num) (b.trans ht.1),r⟩)
    rw [sample_low,sample_last,abs_le]
    have e : t ≤ 1 := r.trans (by norm_num)
    constructor <;> linarith only [abs_le.mp (W.corr P e),abs_le.mp (Y.corr H e),
      abs_le.mp (W.conv P h),abs_le.mp (Y.conv H h)]
  refine close_line (y := sample Polygon.last t) ?_ (Polygon.on_last ⟨r,ht.2⟩)
  have q : 1-u.b < t := by linarith only [b,r]
  rw [Gap.far_zero W.actual P.actual q,Gap.far_zero Y.actual H.actual q,sample_last,abs_le]
  constructor <;> linarith only [abs_le.mp (W.conv P h),abs_le.mp (Y.conv H h)]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.chi_fit
#check @Wide.zeta_fit
#print axioms Wide.chi_fit
#print axioms Wide.zeta_fit
