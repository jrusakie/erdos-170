module

public import Ruler170.JointTriangle

/-! Segundo momento hiperbólico en el triángulo de la antidiagonal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def arch (z : ℝ × ℝ) := cosh (4*(z.1-z.2))
def swell := triangle (fun z ↦ sinh (2*(z.1-z.2))^2)

theorem arch_row {x : ℝ} (h : x ≤ 1-Spectral.origin) :
    (∫ y in Icc Spectral.origin (1-x), arch (x,y)) =
    (sinh (4*(x-Spectral.origin)) - sinh (4*(2*x-1)))/4 := by
  have E (u : ℝ) : HasDerivAt (fun y ↦ -sinh (4*(x-y))/4) (arch (x,u)) u := by
    convert (((((hasDerivAt_id' u).const_sub x).const_mul 4).sinh.neg).div_const 4) using 1
    unfold arch
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith only [h] : Spectral.origin ≤ 1-x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ -sinh (4*(x-y))/4) (fun u _ ↦ E u)
      (Continuous.intervalIntegrable (by unfold arch; fun_prop) _ _),
    show x-(1-x) = 2*x-1 by ring]
  ring

theorem arch_eq : (∫ z in box, triangle arch z ∂plane) = (cosh (4*reach)-1)/16 := by
  let G := fun x ↦ (sinh (4*(x-Spectral.origin)) - sinh (4*(2*x-1)))/4
  let H := fun x ↦ cosh (4*(x-Spectral.origin))/16 - cosh (4*(2*x-1))/32
  have e : (∫ z in box, triangle arch z ∂plane) =
      ∫ x in Icc Spectral.origin (1-Spectral.origin), G x := by
    rw [tri_rows (by unfold arch; fun_prop)]
    exact setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ arch_row hx.2)
  have D (u : ℝ) : HasDerivAt H (G u) u := by
    unfold H G
    convert (((((hasDerivAt_id' u).sub_const Spectral.origin).const_mul 4).cosh.div_const 16).sub
      (((((hasDerivAt_id' u).const_mul 2).sub_const 1).const_mul 4).cosh.div_const 32)) using 1
    ring
  rw [e,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le tri_span,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (fun u _ ↦ D u)
      (Continuous.intervalIntegrable (by unfold G; fun_prop) _ _)]
  unfold H
  rw [sub_self,mul_zero,cosh_zero,
    show 1-Spectral.origin-Spectral.origin = reach by unfold reach; ring,
    show 2*(1-Spectral.origin)-1 = reach by unfold reach; ring,
    show 4*(2*Spectral.origin-1) = -(4*reach) by unfold reach; ring,cosh_neg]
  ring

theorem swell_int : IntegrableOn swell box plane := triangle_int (by fun_prop)
theorem area_int : IntegrableOn area box plane := triangle_int continuous_const

theorem swell_eq : (∫ z in box, swell z ∂plane) = (cosh (4*reach)-1)/32 - reach^2/4 := by
  have eq : swell = fun z ↦ (triangle arch z - area z)/2 := by
    funext z
    unfold swell area triangle arch
    by_cases h : z ∈ {w : ℝ × ℝ | w.1+w.2 ≤ 1}
    · simp only [indicator_of_mem h,show 4*(z.1-z.2) = 2*(2*(z.1-z.2)) by ring,cosh_two_mul (2*(z.1-z.2))]
      linarith only [cosh_sq_sub_sinh_sq (2*(z.1-z.2))]
    simp only [indicator_of_notMem h,sub_self,zero_div]
  have i : IntegrableOn (triangle arch) box plane := triangle_int (by unfold arch; fun_prop)
  rw [eq,integral_div,integral_sub i area_int,arch_eq,area_eq]
  ring

theorem swell_bound : (∫ z in box, swell z ∂plane) ≤ 0.187 := by
  rw [swell_eq]
  linarith only [arch_square,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.789) reach_bounds.1 2]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @arch_eq
#check @swell_eq
#check @swell_bound
#print axioms arch_eq
#print axioms swell_eq
#print axioms swell_bound
