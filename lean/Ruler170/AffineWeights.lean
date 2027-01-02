module

public import Ruler170.TraceCover

/-!
# Two measures encoding a linear action on the residual

The coefficient of a density is restricted to the reference
interval. The second coefficient is a signed measure weighted by
the same exponential on the same closed interval.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def mask (b : ℝ) := (Icc b 1).indicator (Borel.weight b)

theorem mask_good (b : ℝ) : Good (mask b) :=
  (restricted (by unfold Borel.weight; fun_prop)).good

theorem mask_pos (b x : ℝ) : 0 ≤ mask b x :=
  indicator_nonneg (fun _ _ ↦ (weight_pos _ _).le) x

def acting (b : ℝ) : Test →ₗ[ℝ] Test where
  toFun f := by
    refine ⟨fun x ↦ mask b x * f.val x,?_⟩
    obtain ⟨C,c⟩ := (mask_good b).bdd
    obtain ⟨D,d⟩ := (good f).bdd
    refine ⟨(mask_good b).meas.mul (good f).meas,C*D,fun x ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (c x) (d x) (abs_nonneg _) ((abs_nonneg _).trans (c 0))
  map_add' f g := Subtype.ext (funext fun x ↦ mul_add (mask b x) (f.val x) (g.val x))
  map_smul' t f := Subtype.ext (funext fun x ↦ mul_left_comm (mask b x) t (f.val x))

def load (b : ℝ) (μ : Measure ℝ) := μ.withDensity (fun x ↦ ENNReal.ofReal (mask b x))

instance (b : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (load b μ) :=
  isFiniteMeasure_withDensity_ofReal ((mask_good b).integrable μ).hasFiniteIntegral

theorem load_eq (b : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Test) :
    read f (lift (load b μ)) = read (acting b f) (lift μ) := by
  rw [evaluate,load,integral_withDensity_eq_integral_toReal_smul₀
    (mask_good b).meas.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mask_pos _ _),smul_eq_mul]
  rfl

def weighted (b : ℝ) (z : X) : X := by
  refine ⟨z.val.comp (acting b),?_⟩
  obtain ⟨μ,ν,i,j,rfl⟩ := Borel.difference z
  refine ⟨load b μ,load b ν,inferInstance,inferInstance,?_⟩
  apply LinearMap.ext
  intro f
  change read (acting b f) (lift μ - lift ν) =
    read f (lift (load b μ)) - read f (lift (load b ν))
  rw [load_eq,load_eq]
  rfl

theorem cut_int (b : ℝ) (f : Test) :
    Integrable ((Icc b 1).indicator f.val) :=
  (integrable_indicator_iff measurableSet_Icc).mpr ((good f).integrable _)

def density (b : ℝ) (f : Test) := signed _ (cut_int b f)

end Ruler170.Affine
#print axioms Ruler170.Affine.weighted
