module

public import Ruler170.TreeWindows

/-!
# Continuous tests at the joins of a cosine arch

Clamping to the radius gives the first identity. Projecting
onto the plateau gives the second. Both hold at all endpoints.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

namespace Shape
variable {w g a z : ℝ}

theorem arch_eq (h : Arch w g a z) (t : ℝ) :
    arch w g t = cos (w * min |t| g) := by
  by_cases k : |t| < g
  · rw [arch,ite_eq_left k,min_eq_left k.le]
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
    rw [abs_of_nonpos p,mul_neg,cos_neg]
  rw [arch,ite_eq_right k,min_eq_right (not_lt.mp k),h.period,cos_pi_div_two]

theorem sharp_eq (h : Arch w g a z) (t : ℝ) :
    sharp w g a z t = arch w g (t - min z (max (z-a) t)) := by
  have E := h.cut
  by_cases p : t < z-a
  · rw [sharp,ite_eq_left p,max_eq_left p.le,min_eq_right (by linarith : z-a ≤ z)]
    congr 1
    ring
  rw [sharp,ite_eq_right p,max_eq_right (not_lt.mp p)]
  by_cases q : z < t
  · rw [ite_eq_left q,min_eq_left q.le]
  rw [ite_eq_right q,min_eq_right (not_lt.mp q),sub_self,arch,abs_zero,ite_eq_left h.rad,mul_zero,cos_zero]

theorem bell {r : Lobe} (h : Arch r.w r.g r.a r.z) : Continuous r.test.val := by
  change Continuous fun x ↦ arch r.w r.g (x-r.z)
  simp_rw [arch_eq h]
  fun_prop

theorem roof {r : Lobe} (h : Arch r.w r.g r.a r.z) : Continuous r.roof.val := by
  change Continuous fun x ↦ sharp r.w r.g r.a r.z x
  simp_rw [sharp_eq h,arch_eq h]
  fun_prop

theorem vector_cont (t u v : ℝ) : Continuous (vector t u v).val := by
  change Continuous fun x ↦ u*cos (t*(x-1/2)) + v*sin (t*(x-1/2))
  fun_prop

theorem wave_cont (t : ℝ) : Continuous (wave t).val := by
  change Continuous fun x ↦ cos (t*x)
  fun_prop

theorem add {f g : Test} (p : Continuous f.val) (q : Continuous g.val) :
    Continuous (f+g : Test).val := p.add q

theorem sub {f g : Test} (p : Continuous f.val) (q : Continuous g.val) :
    Continuous (f-g : Test).val := p.sub q

theorem mul {f : Test} (t : ℝ) (p : Continuous f.val) :
    Continuous (t • f : Test).val := continuous_const.mul p

end Shape

end Ruler170.Branches.Trees
