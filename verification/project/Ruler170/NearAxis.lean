module

public import Ruler170.NearRoom

/-! Sustitución en norma del eje fijo por los tres tramos certificados de cada dirección. -/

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


def proxy := project proxyU.val proxyV.val 43.437619575 (-8.494467828)

theorem proxy_ok : Signal proxy := directions.ok _ _
theorem proxy_support : Inside proxy := directions.inside _ _

theorem size_multiple {f : ℝ → ℝ} (p : Signal f) (j : dot f f = 1)
    {s : ℝ} (e : |s| ≤ 0.00001) : Size (s • f) 0.00001 := by
  refine ⟨scaled _ p,by norm_num,?_⟩
  rw [← square,dot_mul,mul_dot,j,mul_one,← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e _

theorem proxy_error : Size (proxy - dir) 0.003 := by
  have B : √dx ∈ Icc (0.0258992:ℝ) 0.02589922 := by
    constructor
    · exact (Real.le_sqrt (by norm_num) dx_pos.le).mpr (by norm_num [dx,b₀])
    exact Real.sqrt_le_iff.mpr (by norm_num [dx,b₀])
  have P := size_multiple chosen.one chosen.uu
    (show |43.437619575*√dx-9/8| ≤ 0.00001 by
      rw [abs_le]; constructor <;> linarith only [B.1,B.2])
  have Q := size_multiple chosen.two chosen.vv
    (show |11/50-8.494467828*√dx| ≤ 0.00001 by
      rw [abs_le]; constructor <;> linarith only [B.1,B.2])
  have F := (P.add Q).sub ((directions.err1.scale (by norm_num : (0:ℝ) ≤ 43.437619575)).sub
    (directions.err2.scale (by norm_num : (0:ℝ) ≤ 8.494467828)))
  refine Size.mono ?_ (show 0.00001 + 0.00001 +
    (43.437619575*0.00004+8.494467828*0.00011) ≤ (0.003:ℝ) by norm_num)
  convert F using 1
  funext x
  simp only [proxy,project,dir,Extra.axis,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.proxy_support
#check @NearPrice.proxy_error
#print axioms NearPrice.proxy_support
#print axioms NearPrice.proxy_error
