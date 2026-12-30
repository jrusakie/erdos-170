module

public import Ruler170.FocusContactMinimum
public import Ruler170.FocusEquality
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Uniqueness for the minimizing shape

The atom determines the endpoint value. The equation then upgrades
almost everywhere equality to equality at every point.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Contact
open Exact Stationary Reduction Erdos170

variable {f g : ℝ → ℝ}

theorem auto_congr (e : f =ᵐ[volume] g) (t : ℝ) : phi f t = phi g t := by
  have shift (u v : ℝ → ℝ) :
      (∫ x, u x * v (x+t)) = ∫ x, u (x-t) * v x := by
    rw [← integral_sub_right_eq_self (fun x ↦ u x * v (x+t)) t]
    simp only [sub_add_cancel]
  calc
    phi f t = ∫ x, g x * f (x+t) :=
      integral_congr_ae (e.mono fun x hx ↦ congrArg (fun y ↦ y * f (x+t)) hx)
    _ = ∫ x, g (x-t) * f x := shift g f
    _ = ∫ x, g (x-t) * g x :=
      integral_congr_ae (e.mono fun x hx ↦ congrArg (fun y ↦ g (x-t) * y) hx)
    _ = phi g t := (shift g g).symm

theorem injective (F : Shape f) (G : Shape g)
    (e : Profile.measure (f 1)⁻¹ f = Profile.measure (g 1)⁻¹ g) : f = g := by
  have m := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) e
  change (Profile.measure (f 1)⁻¹ f).real {0} = (Profile.measure (g 1)⁻¹ g).real {0} at m
  rw [Cylinder.atomic (inv_pos.mpr F.2.1),Cylinder.atomic (inv_pos.mpr G.2.1),
    ite_eq_left rfl,ite_eq_left rfl] at m
  have h : f 1 = g 1 := inv_injective m
  rw [Profile.measure,Profile.measure,m,Measure.add_right_inj] at e
  have d : Profile.density f =ᵐ[volume] Profile.density g :=
    (withDensity_eq_iff_of_sigmaFinite F.1.ennreal_ofReal.aemeasurable
      G.1.ennreal_ofReal.aemeasurable).mp e
  have aeq : f =ᵐ[volume] g := by
    filter_upwards [d] with t ht
    simpa only [Profile.density,ENNReal.toReal_ofReal (F.nonneg t),
      ENNReal.toReal_ofReal (G.nonneg t)] using congrArg ENNReal.toReal ht
  funext t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (F.inside t ht).trans (by rw [h,auto_congr aeq t]; exact (G.inside t ht).symm)
  exact (F.off _ ht).trans (G.off _ ht).symm

theorem identifies {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w)
    (G : Shape g) : cost g = Short.answer ↔ g = h := by
  obtain ⟨H,z⟩ := from_profile S.1.profile (Profile.window S.1.atom (axis_bounds S.1.start).1)
  constructor
  · intro eq
    have : IsFiniteMeasure (Profile.measure (g 1)⁻¹ g) := G.trial.finite
    rcases (erdos170.restricted_equality S G.feasible).mp (G.mass_eq.trans eq) with e|e
    · exact injective G H (e.trans (by rw [z]))
    have m := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) e
    change (Profile.measure (g 1)⁻¹ g).real {0} = (reflect (Profile.measure a h)).real {0} at m
    rw [Cylinder.mirror_atom,Cylinder.atomic (inv_pos.mpr G.2.1),ite_eq_left rfl,
      Cylinder.atomic S.1.atom_pos,ite_eq_right one_ne_zero] at m
    exact False.elim ((inv_pos.mpr G.2.1).ne' m)
  rintro rfl
  rw [H.cost_eq,z]
  exact Short.solution_mass S

theorem unique : ∃! h : ℝ → ℝ, Shape h ∧ cost h = Short.answer := by
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  exact ⟨h,attained S,fun _ e ↦ (identifies S e.1).mp e.2⟩

end Ruler170.Contact
#check @Ruler170.Contact.unique
#print axioms Ruler170.Contact.injective
#print axioms Ruler170.Contact.identifies
#print axioms Ruler170.Contact.unique
