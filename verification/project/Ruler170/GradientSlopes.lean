module

public import Ruler170.GradientPulse

/-!
# The two slopes on opposite sides of the diagonal
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

theorem narrow : 1416*dx ≤ 1 := by norm_num [dx,b₀]

theorem width {x y : ℝ} (u : x ∈ mesh) (v : y ∈ mesh) : x-y ≤ 1 :=
  by linarith only [u.2,v.1,narrow]

theorem pulse_val {z : ℝ} (e : z ≠ b₀) (h : z ≤ 1) :
    (pulse b₀).val z = ray z := by
  change (Icc b₀ 1).indicator val z = _
  rcases e.lt_or_gt with u|u
  · rw [left u.le,indicator_of_notMem (show z ∉ Icc b₀ 1 from fun p ↦ u.not_ge p.1)]
  rw [right u,indicator_of_mem (show z ∈ Icc b₀ 1 from ⟨u.le,h⟩)]

theorem pair_val {x y : ℝ} (u : x ∈ mesh) (v : y ∈ mesh) (r : y ≠ x+b₀) (s : y ≠ x-b₀) :
    (pairKernel b₀).val x y = (ray (y-x) + ray (x-y))/2 := by
  simp only [pairKernel,strip,Array2.sym,block,fixed_val,one_mul]
  rw [pulse_val (by intro h; apply r; linarith) (width v u),
    pulse_val (by intro h; apply s; linarith) (width u v)]

def slope : Array2 where
  val x y := ray (y-x) - ray (x-y)
  meas := (regular.meas.comp (measurable_snd.sub measurable_fst)).sub
    (regular.meas.comp (measurable_fst.sub measurable_snd))
  bound := by
    refine ⟨1,fun x y ↦ abs_le.mpr ?_⟩
    constructor <;> linarith only [(ray_bounds (y-x)).1,(ray_bounds (y-x)).2,
      (ray_bounds (x-y)).1,(ray_bounds (x-y)).2]

theorem local_ray {a b : ℝ} {r : ℝ → ℝ} (_h : a ≤ b) (e : Measurable r) :
    IntegrableOn (fun x ↦ ray (r x)) (Ioc a b) := by
  have E : Good (fun x ↦ ray (r x)) :=
    ⟨regular.meas.comp e,1,fun x ↦ by
      rw [abs_of_nonneg (ray_bounds _).1]; exact (ray_bounds _).2⟩
  exact E.integrable _

theorem regular_change {a b : ℝ} (y : ℝ) (h : a ≤ b) :
    change slope a b y = (∫ t in y-b..y-a, ray t) - ∫ t in a-y..b-y, ray t := by
  unfold change
  simp only [slope]
  rw [integral_sub (local_ray h (r := fun x ↦ y-x) (by fun_prop))
    (local_ray h (r := fun x ↦ x-y) (by fun_prop)),← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_of_le h,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right]

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.regular_change
