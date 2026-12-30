module

public import Ruler170.ShiftModerate

/-! Dos secantes y su integral de producto en una banda de curvatura. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Ruler170.Jets.Ranges.Spline

def frac (a b x : ℝ) := (x-a)/(b-a)
def mix (u v t : ℝ) := (1-t)*u + t*v

theorem frac_mem {a b x : ℝ} (ab : a < b) (hx : x ∈ Icc a b) :
    frac a b x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ab.le),
    (div_le_iff₀ (sub_pos.mpr ab)).mpr (by rw [one_mul]; linarith only [hx.2])⟩

theorem restore {a b : ℝ} (ab : a < b) (x : ℝ) : mix a b (frac a b x) = x := by
  have n := (sub_pos.mpr ab).ne'
  unfold mix frac
  field_simp
  ring

theorem line_mix (q : Ruler170.Jets.Ranges.Spline.Line) (a b t : ℝ) :
    line q (mix a b t) + 0.001 = mix (line q a + 0.001) (line q b + 0.001) t := by
  unfold mix line
  ring

theorem mix_le {u v s w t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p : u ≤ s) (q : v ≤ w) :
    mix u v t ≤ mix s w t :=
  add_le_add (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left q ht.1)

theorem line_bound {q : Ruler170.Jets.Ranges.Spline.Line} {a b x u v : ℝ} (ab : a < b) (hx : x ∈ Icc a b)
    (p : line q a + 0.001 ≤ u) (r : line q b + 0.001 ≤ v) :
    line q x ≤ mix u v (frac a b x) - 0.001 := by
  apply le_sub_iff_add_le.mpr
  simpa only [← line_mix,restore ab] using mix_le (frac_mem ab hx) p r

theorem mix_cap {c u v t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (p : u ∈ Icc (0:ℝ) c) (q : v ∈ Icc (0:ℝ) c) :
    mix u v t ∈ Icc (0:ℝ) c := by
  have E (w : ℝ) : mix w w t = w := by unfold mix; ring
  exact ⟨(E 0).symm.trans_le (mix_le ht p.1 q.1),(mix_le ht p.2 q.2).trans_eq (E c)⟩

theorem square_mix {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u v : ℝ) :
    mix u v t ^ 2 ≤ mix (u^2) (v^2) t := by
  unfold mix
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (u-v))]

theorem exp_mix {a b x k l r : ℝ} (ab : a < b) (hx : x ∈ Icc a b)
    (p : exp (k*a) ≤ l) (q : exp (k*b) ≤ r) :
    exp (k*x) ≤ mix l r (frac a b x) := by
  have z := frac_mem ab hx
  have e := convexOn_exp.2 (mem_univ (k*a)) (mem_univ (k*b)) (sub_nonneg.mpr z.2) z.1
    (by ring)
  simp only [smul_eq_mul] at e
  rw [show (1-frac a b x)*(k*a)+frac a b x*(k*b) = k*x from
    calc _ = k*mix a b (frac a b x) := by unfold mix; ring
         _ = _ := by rw [restore ab]] at e
  exact e.trans (mix_le z p q)

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.line_bound
#check @Shift.mix_cap
#check @Shift.square_mix
#check @Shift.exp_mix
#print axioms Shift.line_bound
#print axioms Shift.mix_cap
#print axioms Shift.square_mix
#print axioms Shift.exp_mix
