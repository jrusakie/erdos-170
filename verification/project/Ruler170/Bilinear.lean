module

public import Ruler170.Tests

/-!
# Bilinear correlation on differences of finite measures

The sign convention is y-x. Closure and the comparison with the image of
the product are proved here, rather than imposed on a model of the identity.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel

def shift (x : ℝ) : Test →ₗ[ℝ] Test where
  toFun f := ⟨fun y ↦ f.val (y-x),(good f).comp (measurable_id.sub measurable_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem single (ν : Measure ℝ) [IsFiniteMeasure ν] (f : Test) :
    Good (fun x ↦ read (shift x f) (lift ν)) := by
  obtain ⟨c,hc⟩ := (good f).bdd
  have sm : StronglyMeasurable (fun z : ℝ × ℝ ↦ f.val (z.2-z.1)) :=
    ((good f).meas.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable
  refine ⟨sm.integral_prod_right'.measurable, c * ν.real univ, fun x ↦ ?_⟩
  rw [evaluate,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hc (y-x)))

theorem slice_good (z : X) (f : Test) :
    Good (fun x ↦ read (shift x f) z) := by
  obtain ⟨μ,ν,i,j,rfl⟩ := difference z
  have e : (fun x ↦ read (shift x f) (lift μ - lift ν)) =
      (fun x ↦ read (shift x f) (lift μ)) - (fun x ↦ read (shift x f) (lift ν)) := by
    funext x
    exact _root_.map_sub (read (shift x f)) (lift μ) (lift ν)
  rw [e]
  exact (single μ f).sub (single ν f)

def slice (z : X) : Test →ₗ[ℝ] Test where
  toFun f := ⟨fun x ↦ read (shift x f) z,slice_good z f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact (z.val.comp (shift x)).map_add f g
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact (z.val.comp (shift x)).map_smul c f

theorem slice_add (x y : X) (f : Test) : slice (x+y) f = slice x f + slice y f := rfl
theorem slice_smul (a : ℝ) (x : X) (f : Test) : slice (a • x) f = a • slice x f := rfl

def raw : X →ₗ[ℝ] X →ₗ[ℝ] Functional :=
  LinearMap.mk₂ ℝ (fun x y : X ↦ x.val.comp (slice y)) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun x y z ↦ LinearMap.ext fun f ↦ x.val.map_add (slice y f) (slice z f))
    (fun a x y ↦ LinearMap.ext fun f ↦ x.val.map_smul a (slice y f))

def mixed (μ ν : Measure ℝ) := (μ.prod ν).map (fun z : ℝ × ℝ ↦ z.2-z.1)

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

instance : IsFiniteMeasure (mixed μ ν) := by unfold mixed; infer_instance

theorem integrable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : Test) :
    Integrable (fun z : ℝ × ℝ ↦ f.val (z.2-z.1)) (μ.prod ν) := by
  obtain ⟨c,hc⟩ := (good f).bdd
  have h := (good f).meas.comp (measurable_snd.sub measurable_fst)
  exact Integrable.mono' (integrable_const c) h.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hc (z.2-z.1)))

theorem raw_action (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    raw (lift μ) (lift ν) = action (mixed μ ν) := by
  apply LinearMap.ext
  intro f
  change (∫ x, ∫ y, f.val (y-x) ∂ν ∂μ) = ∫ t, f.val t ∂mixed μ ν
  rw [mixed,integral_map (by fun_prop) (good f).meas.aestronglyMeasurable,
    integral_prod _ (integrable μ ν f)]

theorem closed (x y : X) : raw x y ∈ space := by
  obtain ⟨ρ,τ,i,j,rfl⟩ := difference x
  obtain ⟨μ,ν,k,l,rfl⟩ := difference y
  rw [_root_.map_sub raw (lift ρ) (lift τ), LinearMap.sub_apply,
    _root_.map_sub (raw (lift ρ)) (lift μ) (lift ν), _root_.map_sub (raw (lift τ)) (lift μ) (lift ν),
    raw_action,raw_action,raw_action,raw_action]
  exact space.sub_mem
    (space.sub_mem (lift (mixed ρ μ)).property (lift (mixed ρ ν)).property)
    (space.sub_mem (lift (mixed τ μ)).property (lift (mixed τ ν)).property)

def corr : X →ₗ[ℝ] X →ₗ[ℝ] X :=
  LinearMap.mk₂ ℝ (fun x y ↦ (⟨raw x y,closed x y⟩ : X))
    (fun x y z ↦ Subtype.ext (by change raw (x+y) z = raw x z + raw y z; rw [map_add]; rfl))
    (fun a x y ↦ Subtype.ext (by change raw (a • x) y = a • raw x y; rw [map_smul]; rfl))
    (fun x y z ↦ Subtype.ext ((raw x).map_add y z))
    (fun a x y ↦ Subtype.ext ((raw x).map_smul a y))

theorem positive (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    corr (lift μ) (lift ν) = lift (mixed μ ν) := Subtype.ext (raw_action μ ν)

theorem diagonal (μ : Measure ℝ) [IsFiniteMeasure μ] :
    corr (lift μ) (lift μ) = lift (Ruler170.Dual.correlation μ) := positive μ μ

theorem pairing (f : Test) (x y : X) :
    read f (corr x y) = read (slice y f) x := rfl

end Ruler170.Borel
#print axioms Ruler170.Borel.positive
