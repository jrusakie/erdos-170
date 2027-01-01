module

public import Ruler170.Condensation
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Bounded Borel tests and the space of differences of finite measures

A measure acts on all bounded Borel functions, including indicators of
singletons. The subspace below consists of differences of such actions.
This presentation avoids any choice of Jordan decompositions.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped NNReal
noncomputable section

namespace Ruler170.Borel

structure Good (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ c : ℝ, ∀ t, |f t| ≤ c

namespace Good
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Good fun _ ↦ a := ⟨measurable_const, |a|, fun _ ↦ le_rfl⟩

theorem add (h : Good f) (k : Good g) : Good (f+g) := by
  obtain ⟨c,hc⟩ := h.bdd
  obtain ⟨d,hd⟩ := k.bdd
  exact ⟨h.meas.add k.meas,c+d,fun x ↦ (abs_add_le ..).trans (add_le_add (hc x) (hd x))⟩

theorem smul (h : Good f) (a : ℝ) : Good (a • f) := by
  obtain ⟨c,hc⟩ := h.bdd
  refine ⟨measurable_const.mul h.meas,|a| * c,fun x ↦ ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)

theorem sub (h : Good f) (k : Good g) : Good (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem comp (h : Good f) (k : Measurable g) : Good (f ∘ g) := by
  obtain ⟨c,hc⟩ := h.bdd
  exact ⟨h.meas.comp k,c,fun x ↦ hc (g x)⟩

theorem integrable (h : Good f) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨c,hc⟩ := h.bdd
  exact Integrable.mono' (integrable_const c) h.meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hc x))
end Good

def tests : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Good f}
  zero_mem' := Good.const 0
  add_mem' := fun hf hg ↦ Good.add hf hg
  smul_mem' := fun a _ h ↦ Good.smul h a

abbrev Test := ↥tests

theorem good (f : Test) : Good f.val := f.property

abbrev Functional := Test →ₗ[ℝ] ℝ

def action (μ : Measure ℝ) [IsFiniteMeasure μ] : Functional where
  toFun f := ∫ t, f.val t ∂μ
  map_add' f g := integral_add ((good f).integrable μ) ((good g).integrable μ)
  map_smul' c f := integral_smul c f.val

theorem action_zero : action 0 = 0 := by
  ext f
  exact integral_zero_measure _

theorem action_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    action (μ+ν) = action μ + action ν := by
  ext f
  exact integral_add_measure ((good f).integrable μ) ((good f).integrable ν)

theorem action_scale (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 ≤ a) :
    action (a.toNNReal • μ) = a • action μ := by
  ext f
  change (∫ t, f.val t ∂a.toNNReal • μ) = a • (∫ t, f.val t ∂μ)
  rw [integral_smul_nnreal_measure, NNReal.smul_def,Real.coe_toNNReal _ ha]

def space : Submodule ℝ Functional where
  carrier := {x | ∃ μ ν : Measure ℝ, ∃ (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν),
    x = action μ - action ν}
  zero_mem' := ⟨0,0,inferInstance,inferInstance,(sub_self _).symm⟩
  add_mem' := by
    rintro x y ⟨μ,ν,i,j,rfl⟩ ⟨ρ,τ,k,l,rfl⟩
    refine ⟨μ+ρ,ν+τ,inferInstance,inferInstance,?_⟩
    rw [action_add,action_add]
    abel
  smul_mem' := by
    rintro a x ⟨μ,ν,i,j,rfl⟩
    rcases le_total 0 a with ha|ha
    · exact ⟨a.toNNReal • μ,a.toNNReal • ν,inferInstance,inferInstance,by
        rw [action_scale _ ha,action_scale _ ha,smul_sub]⟩
    · exact ⟨(-a).toNNReal • ν,(-a).toNNReal • μ,inferInstance,inferInstance,by
        rw [action_scale _ (neg_nonneg.mpr ha),action_scale _ (neg_nonneg.mpr ha)]; module⟩

abbrev X := ↥space

def lift (μ : Measure ℝ) [IsFiniteMeasure μ] : X :=
  ⟨action μ,μ,0,inferInstance,inferInstance,by rw [action_zero,sub_zero]⟩

theorem difference (x : X) :
    ∃ μ ν : Measure ℝ, ∃ (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν), x = lift μ - lift ν := by
  obtain ⟨μ,ν,i,j,e⟩ := x.property
  exact ⟨μ,ν,i,j,Subtype.ext e⟩

theorem lift_sum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    lift (μ+ν) = lift μ + lift ν := Subtype.ext (action_add μ ν)

theorem scale (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 ≤ a) :
    lift (a.toNNReal • μ) = a • lift μ := Subtype.ext (action_scale μ ha)

def read (f : Test) : X →ₗ[ℝ] ℝ where
  toFun x := x.val f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Test) :
    read f (lift μ) = ∫ t, f.val t ∂μ := rfl

theorem detect {x y : X} (h : ∀ f : Test, read f x = read f y) : x = y := by
  apply Subtype.ext
  exact LinearMap.ext h

def total := read (⟨fun _ ↦ 1,Good.const 1⟩ : Test)

theorem weigh (μ : Measure ℝ) [IsFiniteMeasure μ] : total (lift μ) = μ.real univ := by
  change (∫ _t, (1:ℝ) ∂μ) = _
  rw [integral_const,smul_eq_mul,mul_one]

end Ruler170.Borel
#print axioms Ruler170.Borel.difference
