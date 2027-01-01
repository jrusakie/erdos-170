module

public import Ruler170.SmoothPay

/-! Integración del error completo tras pagar las tres rampas y el escalón. -/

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

theorem Size.scale {f : ℝ → ℝ} {a s : ℝ} (h : Size f a) (l : 0 ≤ s) :
    Size (s • f) (s*a) := by
  refine ⟨scaled _ h.regular,mul_nonneg l h.positive,?_⟩
  rw [← square,dot_mul,mul_dot,square,← mul_assoc,← pow_two,mul_pow]
  exact mul_le_mul_of_nonneg_left h.energy (sq_nonneg _)

def cover (b z : ℝ) :=
  (z^2) • (Wide.left b outTest + Wide.rightSide b inTest) +
  (8e-8:ℝ) • (Wide.left b (fixed 1) + Wide.rightSide b (fixed 1))

theorem cover_size {b : ℝ} (h : NearKnot b) (z : ℝ) : Size (cover b z) (47*z^2 + 4e-7) := by
  have U := h.2.trans knot_box.2
  have A := ((left_box U).add (right_box h.1)).scale (sq_nonneg z)
  have D := ((left_one U).add (right_one h.1)).scale (by norm_num : (0:ℝ) ≤ 8e-8)
  exact (A.add D).mono (by linarith only [sq_nonneg z])

variable {u : Front} {q r : Spline.Data} {j k : Law.Trio} (d : Data u q r j k)
    {t w z : ℝ} (ht : t ∈ Ioo (0:ℝ) u.b) (hw : w ∈ Icc (0:ℝ) 0.055) (hz : |z| ≤ 0.055)

include d ht hw hz in
theorem Data.covered (x : ℝ) : regular u w t z j k x ^ 2 ≤ cover u.b z x ^ 2 := by
  by_cases a : x ∈ Icc (u.b-w) (1+w)
  · have l : 0.10 < x := by linarith only [d.knot.1,a.1,hw.2]
    have v : x ≤ 1.06 := by linarith only [a.2,hw.2]
    have xp : x ∈ Wide.pad := ⟨by linarith only [l],by linarith only [v]⟩
    have H := d.bound_left ht (show x ∈ Icc (0.10:ℝ) 1.06 from ⟨l.le,v⟩) hz
    have J := d.bound_right ht (show x ∈ Icc (0.10:ℝ) 1.06 from ⟨l.le,v⟩) hz
    have p := sqrt_nonneg (Borel.weight u.b x)
    change (lo u.b w x*leftErr u j x t z + hi u.b w x*rightErr u k x t z)^2 ≤ _
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans ?_) 2
    rw [abs_mul,abs_mul,lo,hi,indicator_of_mem a,indicator_of_mem a,
      abs_of_nonneg (inv_nonneg.mpr p),abs_of_nonneg p]
    apply (add_le_add (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr p))
      (mul_le_mul_of_nonneg_left J p)).trans_eq
    simp only [cover,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Wide.left,Wide.rightSide,
      indicator_of_mem xp,fixed_val,outTest,inTest,ite_eq_right l.not_ge]
    ring
  have E : regular u w t z j k x = 0 := by simp [regular,lo,hi,a]
  rw [E,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

include d in
theorem Data.moves : Moves u := by
  apply moves_of_regular d.knot d.start d.slopes
  intro t t0 w w0 z z0
  have E := cover_size d.knot z
  exact le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    E.regular.regular.second (ae_of_all _ (d.covered t0 w0 z0))) E.energy

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.cover_size
#check @Smooth.Data.covered
#check @Smooth.Data.moves
#print axioms Smooth.cover_size
#print axioms Smooth.Data.covered
#print axioms Smooth.Data.moves
