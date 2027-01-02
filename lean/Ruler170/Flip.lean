module

public import Ruler170.Bilinear

/-!
# Reflection, the origin and exchange of factors
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel

def origin := lift (dirac (0:ℝ))
def flip := corr.flip origin
def rev (f : Test) : Test := ⟨fun x ↦ f.val (-x),(good f).comp measurable_neg⟩

theorem at_origin (f : Test) : read f origin = f.val 0 := integral_dirac _ _

theorem origin_left (x : X) : corr origin x = x := by
  refine detect fun f ↦ ?_
  rw [pairing,at_origin]
  have e : shift 0 f = f := by
    apply Subtype.ext
    funext t
    exact congrArg f.val (sub_zero t)
  change read (shift 0 f) x = _
  rw [e]

theorem origin_right (x : X) : corr x origin = flip x := rfl

theorem reverse_read (x : X) (f : Test) : read f (flip x) = read (rev f) x := by
  have E : slice origin f = rev f := by
    apply Subtype.ext
    funext t
    change read (shift t f) origin = f.val (-t)
    rw [at_origin]
    exact congrArg f.val (zero_sub _)
  rw [← origin_right,pairing,E]

theorem exchange (x y : X) (f : Test) : read f (corr x y) = read (rev f) (corr y x) := by
  have H (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      read f (corr (lift μ) (lift ν)) = read (rev f) (corr (lift ν) (lift μ)) := by
    change (∫ t, ∫ s, f.val (s-t) ∂ν ∂μ) = ∫ s, ∫ t, f.val (-(t-s)) ∂μ ∂ν
    have I : Integrable (Function.uncurry (fun t s ↦ f.val (s-t))) (μ.prod ν) :=
      integrable μ ν f
    rw [integral_integral_swap I]
    simp only [neg_sub]
  obtain ⟨ρ,τ,i,j,rfl⟩ := difference x
  obtain ⟨μ,ν,k,l,rfl⟩ := difference y
  have D (u v z : X) (g : Test) :
      read g (corr (u-v) z) = read g (corr u z) - read g (corr v z) :=
    _root_.map_sub ((read g).comp (corr.flip z)) u v
  have E (u v z : X) (g : Test) :
      read g (corr u (v-z)) = read g (corr u v) - read g (corr u z) :=
    _root_.map_sub ((read g).comp (corr u)) v z
  rw [D,D,E,E,E,E,H,H,H,H]
  ring

theorem mirror (x y : X) : flip (corr x y) = corr y x := by
  apply detect
  intro f
  rw [reverse_read,exchange y x f]

theorem reverse_lift (μ : Measure ℝ) [IsFiniteMeasure μ] :
    flip (lift μ) = lift (μ.map Neg.neg) := by
  apply detect
  intro f
  rw [reverse_read,evaluate,evaluate,integral_map measurable_neg.aemeasurable
    (good f).meas.aestronglyMeasurable]
  rfl

theorem twice (x : X) : flip (flip x) = x := by
  rw [← origin_right x,mirror,origin_left]

theorem negative (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Test) :
    read f (flip (lift μ)) = ∫ t, f.val (-t) ∂μ := by
  rw [reverse_read]
  rfl

theorem rev_eq {f : Test} (h : ∀ t, f.val (-t) = f.val t) : rev f = f :=
  Subtype.ext (funext h)

def form (f : Test) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ read f (corr x y))
    (fun x y z ↦ _root_.map_add ((read f).comp (corr.flip z)) x y)
    (fun a x y ↦ ((read f).comp (corr.flip y)).map_smul a x)
    (fun x y z ↦ _root_.map_add ((read f).comp (corr x)) y z)
    (fun a x y ↦ ((read f).comp (corr x)).map_smul a y)

theorem form_symmetric {f : Test} (h : ∀ t, f.val (-t) = f.val t) (x y : X) :
    form f x y = form f y x := (exchange x y f).trans (by rw [rev_eq h]; rfl)

theorem form_origin (f : Test) : form f origin = read f :=
  LinearMap.ext fun x ↦ congrArg (read f) (origin_left x)

theorem mass_origin : total origin = 1 := at_origin _

end Ruler170.Borel
#print axioms Ruler170.Borel.exchange
