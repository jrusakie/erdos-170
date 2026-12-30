module

public import Ruler170.RapidKnots
public import Ruler170.RapidRational

/-! A common denominator and a depth sufficient for the two polynomial residuals. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Construct.TrialData
open Exact PolynomialTrial Control

variable (T : TrialData)

def coords := T.s :: T.u :: (rationals T.g ++ rationals T.q)
def den := denominator T.coords
def order := max 5 (max (degreeBound T.g) (degreeBound T.q))

theorem den_pos : 0 < T.den := denominator_pos _
theorem width_ok : 0 < width T.order T.den := width_pos T.den_pos _

theorem data :
    T.s.den ∣ T.den ∧ T.u.den ∣ T.den ∧
    (∀ a ∈ rationals T.g, a.den ∣ T.den) ∧ (∀ a ∈ rationals T.q, a.den ∣ T.den) := by
  have H := denominator_spec T.coords
  change ∀ a ∈ T.s :: T.u :: (rationals T.g ++ rationals T.q), a.den ∣ T.den at H
  rwa [List.forall_mem_cons,List.forall_mem_cons,denominators_append] at H

theorem degrees : 5 ≤ T.order ∧ degreeBound T.g ≤ T.order ∧ degreeBound T.q ≤ T.order :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

def built : Offer :=
  ⟨⟨width T.order T.den,T.width_ok,knot T.order T.den T.s⟩,
    chart T.order T.den T.g,chart T.order T.den T.q,T.u,depth T.order⟩

theorem built_eq :
    T.built = offer (width T.order T.den) T.order T.den (knot T.order T.den T.s)
      (scaled T.den T.u) (sheet T.order T.den T.g) (sheet T.order T.den T.q) (depth T.order) := by
  have p : 0 < (T.den:ℝ) := by exact_mod_cast T.den_pos
  have H : (scaled T.den T.u:ℚ)/T.den = T.u := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,scaled_val T.data.2.1]
    exact mul_div_cancel_left₀ _ p.ne'
  simp only [offer,max_eq_right (show 1 ≤ width T.order T.den from T.width_ok),H]
  rfl

theorem front : T.built.grid.front = T.s := by
  apply Rat.cast_injective (α := ℝ)
  rw [Grid.front,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  change (knot T.order T.den T.s:ℝ) / (width T.order T.den:ℝ) = _
  rw [knot_val T.data.1]
  exact mul_div_cancel_left₀ _ T.built.grid.pos.ne'

theorem layout : Layout T.built T.order :=
  ⟨T.degrees.1,depth_ratio _,knot_dvd _ _ _,width_dvd _ _,
    chart_shape _ _ T.degrees.2.1,chart_shape _ _ T.degrees.2.2⟩

theorem primary {x : ℝ} (hx : x ∈ Icc (T.s:ℝ) 1) :
    T.built.G x = traceVal T.g x := by
  have h : x ∈ Icc (T.built.grid.front:ℝ) 1 := by rwa [T.front]
  rw [Offer.G,Grid.on_grid _ _ h]
  exact chart_val T.den_pos T.g T.degrees.2.1 T.data.2.2.1 x

theorem adjoint {x : ℝ} (hx : x ∈ Icc (T.s:ℝ) 1) :
    T.built.Q x = traceVal T.q x := by
  have h : x ∈ Icc (T.built.grid.front:ℝ) 1 := by rwa [T.front]
  rw [Offer.Q,Grid.on_grid _ _ h]
  exact chart_val T.den_pos T.q T.degrees.2.2 T.data.2.2.2 x

end Ruler170.Rapid.Construct.TrialData
open Ruler170.Rapid.Construct.TrialData
#print axioms built
#print axioms built_eq
#print axioms front
#print axioms layout
#print axioms primary
#print axioms adjoint
