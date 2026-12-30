module

public import Ruler170.TinyInside

/-! Extensiones par e impar del intervalo de frecuencias, incluido el valor puntual en cero. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter
open scoped Topology
open Strip
namespace Tiny

def band (j : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  (Icc (0:ℝ) 1).indicator g x + (-1:ℝ)^j * (Ioc (0:ℝ) 1).indicator g (-x)

variable {g : ℝ → ℝ}

theorem band_int (j : ℕ) (h : Continuous g) : Integrable (band j g) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr h.integrableOn_Icc).add
    (((integrable_indicator_iff measurableSet_Ioc).mpr
      (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).comp_neg.const_mul _)

theorem band_sq (j : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    (band j g x)^2 = band 0 (fun t ↦ g t ^ 2) x := by
  by_cases a : x ∈ Icc (0:ℝ) 1
  · have b : -x ∉ Ioc (0:ℝ) 1 := fun k ↦ (neg_nonpos.mpr a.1).not_gt k.1
    simp [band,a,b]
  by_cases b : -x ∈ Ioc (0:ℝ) 1
  · simp [band,a,b,mul_pow,← pow_mul,show j*2=2*j by omega,pow_mul (-1:ℝ) 2]
  simp [band,a,b]

theorem band_reg (j : ℕ) (h : Continuous g) : Regular (band j g) := by
  refine ⟨band_int j h,?_⟩
  simp_rw [band_sq]
  exact band_int 0 (h.pow 2)

theorem band_mass (j : ℕ) (h : Continuous g) :
    Spectral.weight (band j g) = 2*∫ t in (0:ℝ)..1, g t ^ 2 := by
  let f := fun t ↦ g t ^ 2
  have P : Continuous f := h.pow 2
  have A := (integrable_indicator_iff (μ:=volume) (f:=f) measurableSet_Icc).mpr
    (P.integrableOn_Icc (a:=0) (b:=1))
  have B := (integrable_indicator_iff (μ:=volume) (f:=f) measurableSet_Ioc).mpr
    (P.integrableOn_Icc.mono_set (Ioc_subset_Icc_self (a:=0) (b:=1)))
  simp only [Spectral.weight,band_sq]
  simp only [band,pow_zero,one_mul]
  rw [integral_add A B.comp_neg,integral_neg_eq_self ((Ioc (0:ℝ) 1).indicator f) volume,
    integral_indicator measurableSet_Icc,integral_indicator measurableSet_Ioc,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one,two_mul]

theorem band_even (g : ℝ → ℝ) :
    band 0 g = (Icc (-1:ℝ) 1).indicator (fun x ↦ g |x|) := by
  funext x
  rcases le_or_gt 0 x with a|a
  · have b : -x ∉ Ioc (0:ℝ) 1 := fun k ↦ (neg_nonpos.mpr a).not_gt k.1
    have H : x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (0:ℝ) 1 := by simp only [mem_Icc];constructor <;> intro k <;> constructor <;> linarith [k.1,k.2]
    by_cases q : x ∈ Icc (0:ℝ) 1 <;> simp [band,H,a,b,q,abs_of_nonneg]
  have b : x ∉ Icc (0:ℝ) 1 := fun k ↦ a.not_ge k.1
  have H : x ∈ Icc (-1:ℝ) 1 ↔ -x ∈ Ioc (0:ℝ) 1 := by simp only [mem_Icc,mem_Ioc];constructor <;> intro k <;> constructor <;> linarith [k.1,k.2]
  by_cases q : -x ∈ Ioc (0:ℝ) 1 <;> simp [band,H,b,q,abs_of_neg a]

theorem band_off (j : ℕ) (g : ℝ → ℝ) {x : ℝ} (h : 1 < |x|) : band j g x = 0 := by
  have A : x ∉ Icc (0:ℝ) 1 := fun k ↦ h.not_ge (by rw [abs_of_nonneg k.1];exact k.2)
  have B : -x ∉ Ioc (0:ℝ) 1 := fun k ↦ h.not_ge (by rw [abs_of_neg (neg_pos.mp k.1)];exact k.2)
  simp [band,A,B]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.band_reg
#check @Ruler170.FinitePoly.Tiny.band_mass
#check @Ruler170.FinitePoly.Tiny.band_even
#check @Ruler170.FinitePoly.Tiny.band_off
#print axioms Ruler170.FinitePoly.Tiny.band_reg
#print axioms Ruler170.FinitePoly.Tiny.band_mass
#print axioms Ruler170.FinitePoly.Tiny.band_even
#print axioms Ruler170.FinitePoly.Tiny.band_off
