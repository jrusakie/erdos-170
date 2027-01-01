module

public import Ruler170.JointLagIntegral

/-! Integración sobre la parte de la malla donde el argumento suma no sobrepasa uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def triangle (F : ℝ × ℝ → ℝ) :=
  {z : ℝ × ℝ | z.1 + z.2 ≤ 1}.indicator F

theorem triangle_int {F : ℝ × ℝ → ℝ} (h : Continuous F) :
    IntegrableOn (triangle F) box plane :=
  (continuous_int h).indicator (measurableSet_le (measurable_fst.add measurable_snd)
    measurable_const)

theorem span_le : 1-Spectral.origin ≤ roof := by
  norm_num [roof,Spectral.origin,dx,b₀]

theorem tri_span : Spectral.origin ≤ 1-Spectral.origin := by
  have E := reach_bounds.1
  unfold reach at E
  linarith only [E]

theorem restrict_top {x : ℝ} (h : x ≤ roof) :
    mesh ∩ Iic x = Icc Spectral.origin x := by
  ext y
  change (Spectral.origin ≤ y ∧ y ≤ roof) ∧ y ≤ x ↔ Spectral.origin ≤ y ∧ y ≤ x
  exact ⟨fun p ↦ ⟨p.1.1,p.2⟩,fun p ↦ ⟨⟨p.1,p.2.trans h⟩,p.2⟩⟩

theorem tri_rows {F : ℝ × ℝ → ℝ} (h : Continuous F) :
    (∫ z in box, triangle F z ∂plane) =
    ∫ x in Icc Spectral.origin (1-Spectral.origin), ∫ y in Icc Spectral.origin (1-x), F (x,y) := by
  let G := fun x ↦ ∫ y in Icc Spectral.origin (1-x), F (x,y)
  rw [rows (triangle_int h),← restrict_top span_le,← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have e : (fun y ↦ triangle F (x,y)) = (Iic (1-x)).indicator (fun y ↦ F (x,y)) := by
    funext y
    simp only [triangle,indicator,mem_ofPred_eq,mem_Iic,
      show x+y ≤ 1 ↔ y ≤ 1-x by constructor <;> intro <;> linarith]
  have r := sub_le_sub_left hx.1 1
  dsimp only
  rw [e,setIntegral_indicator measurableSet_Iic,restrict_top (r.trans span_le)]
  change G x = (Iic (1-Spectral.origin)).indicator G x
  by_cases a : x ∈ Iic (1-Spectral.origin)
  · rw [indicator_of_mem a]
  rw [indicator_of_notMem a]
  exact (by
    simp only [mem_Iic,not_le] at a
    unfold G
    rw [Icc_eq_empty_of_lt (by linarith only [a] : 1-x < Spectral.origin),setIntegral_empty])

def area := triangle (fun _ ↦ 1)

theorem area_eq : (∫ z in box, area z ∂plane) = reach^2 / 2 := by
  rw [area,tri_rows continuous_const]
  have a : (∫ x in Icc Spectral.origin (1-Spectral.origin),
      ∫ _y in Icc Spectral.origin (1-x), (1:ℝ)) =
      ∫ x in Icc Spectral.origin (1-Spectral.origin), (1-Spectral.origin-x) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x h
    dsimp only
    rw [setIntegral_const,smul_eq_mul,mul_one,volume_real_Icc,
      max_eq_left (by linarith only [h.2] : 0 ≤ 1-x-Spectral.origin)]
    ring
  have D (x : ℝ) : HasDerivAt (fun t ↦ -((1-Spectral.origin-t)^2)/2)
      (1-Spectral.origin-x) x := by
    convert ((((hasDerivAt_id' x).const_sub (1-Spectral.origin)).pow 2).neg.div_const 2) using 1
    ring
  rw [a,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le tri_span,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -((1-Spectral.origin-t)^2)/2) (fun x _ ↦ D x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),reach]
  ring

theorem area_bound : (∫ z in box, area z ∂plane) ≤ 0.313 := by
  rw [area_eq]
  linarith only [pow_le_pow_left₀ (by linarith only [reach_bounds.1] : 0 ≤ reach)
    reach_bounds.2 2]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @tri_rows
#check @area_bound
#print axioms tri_rows
#print axioms area_bound
