module

public import Ruler170.TinyRemainder

/-! Corte recto y un segundo factor constante de masa pequeña. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

variable {L : ℝ} {g : ℝ → ℝ}

def slice (L : ℝ) (g : ℝ → ℝ) := (Icc (-L) L).indicator g

def floorMass (L : ℝ) := √0.05 / L
def level (L : ℝ) := floorMass L / (2*L)
def flatPart (L : ℝ) := slice L (fun _ ↦ level L)
def raw (L : ℝ) : Pair := fun i ↦ if i = 0 then slice L f else flatPart L

theorem slice_in {x : ℝ} (h : x ∈ Icc (-L) L) : slice L g x = g x :=
  indicator_of_mem h _

theorem slice_out {x : ℝ} (h : x ∉ Icc (-L) L) : slice L g x = 0 :=
  indicator_of_notMem h _

theorem slice_support (h : Continuous g) (e : ∀ x, g (-x) = g x) :
    Support L (slice L g) := by
  refine ⟨Shares.restricted h,fun x ↦ ?_,fun _ a ↦ slice_out a⟩
  have E : -x ∈ Icc (-L) L ↔ x ∈ Icc (-L) L := by
    rw [mem_Icc,mem_Icc,← abs_le,← abs_le,abs_neg]
  by_cases a : x ∈ Icc (-L) L
  · rw [slice_in (E.mpr a),slice_in a,e]
  rw [slice_out a,slice_out (mt E.mp a)]

theorem raw_support (L : ℝ) : ∀ i, Support L (raw L i) := by
  intro i
  unfold raw
  split
  · exact slice_support f_cont f_even
  exact slice_support continuous_const fun _ ↦ rfl

theorem slice_area (L : ℝ) (g : ℝ → ℝ) : (∫ x, slice L g x) = ∫ x in Icc (-L) L, g x :=
  integral_indicator measurableSet_Icc

theorem slice_product (L : ℝ) (g p : ℝ → ℝ) :
    (∫ x, slice L g x * p x) = ∫ x in Icc (-L) L, g x * p x := by
  simp_rw [slice,← indicator_mul_left,integral_indicator measurableSet_Icc]

theorem even_area (h : 0 ≤ L) (i : Integrable g) (e : ∀ x, g (-x) = g x) :
    (∫ x in Icc (-L) L, g x) = (∫ x, g x) - 2*(∫ x in Ioi L, g x) := by
  have U := intervalIntegral.integral_Iic_sub_Iic (a:=-L) (b:=L) i.integrableOn i.integrableOn
  have V := intervalIntegral.integral_Iic_add_Ioi (b:=L) i.integrableOn i.integrableOn
  have W := integral_comp_neg_Ioi L g
  simp_rw [e] at W
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self h),← U,← V,← W]
  ring

theorem floor_range (h : 358 ≤ L) : 0 < floorMass L ∧ floorMass L ≤ 0.001 := by
  have P : 0 < L := by linarith
  refine ⟨by unfold floorMass;positivity,?_⟩
  rw [floorMass,div_le_iff₀ P]
  exact (show √(0.05:ℝ) ≤ 0.3 by rw [Real.sqrt_le_iff];norm_num).trans (by linarith)

theorem floor_sq (h : 0 < L) : floorMass L ^ 2 * L^2 = 0.05 := by
  rw [floorMass,div_pow,sq_sqrt (by norm_num)]
  field_simp

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.raw_support
#check @Ruler170.FinitePoly.Tiny.even_area
#check @Ruler170.FinitePoly.Tiny.floor_sq
#print axioms Ruler170.FinitePoly.Tiny.raw_support
#print axioms Ruler170.FinitePoly.Tiny.even_area
#print axioms Ruler170.FinitePoly.Tiny.floor_sq
