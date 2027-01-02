module

public import Ruler170.TraceChosen

/-! Las ecuaciones necesarias a la derecha del extremo original del soporte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

structure Extended (u : Front) : Prop where
  response : ∀ x ∈ Icc u.b 1.2, u.a * u.Y.val x + (Borel.both u.H u.Y).val x =
    u.W.val x + (right u.P u.W).val x
  adjoint : ∀ x ∈ Icc u.b 1.2, u.a * u.W.val x + (∫ y, u.h y * u.W.val (x-y)) = 1
  even : ∀ x, u.W.val (-x) = u.W.val x
  offW : ∀ x, |x| ∉ Icc u.b 1.2 → u.W.val x = 0
  offY : ∀ x, x ∉ Icc u.b 1.2 → u.Y.val x = 0

variable {u : Front} {A : Axes} {Z : Test}

theorem Extended.base (e : Extended u) : AtZero.Equation u :=
  fun x hx ↦ e.response x ⟨hx.1,hx.2.trans (by norm_num)⟩

theorem extended (d : Domain (exactSource A Z) u) : Extended u := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  rw [exactSource_eq A Z S P] at d
  constructor
  · intro x hx
    rw [d.first,d.second]
    exact (S.answerY_ok P).eqn x hx
  · rw [d.first]
    exact S.extension_recurrence
  · rw [d.first]
    exact S.extension_even
  · rw [d.first]
    exact S.extension_off
  · rw [d.second]
    exact (S.answerY_ok P).off

/-- El intervalo (1,1.05] queda fuera del alcance del núcleo si x ≤ 1.05. -/
def tailChange (u : Front) : Front :=
  let v : Test := ⟨fun _ ↦ 1, measurable_const, ⟨1,fun _ ↦ by norm_num⟩⟩
  {u with Y := u.Y + Stationary.Solution.responseCut 1.01 1.05 v}

theorem change_left (x : ℝ) (hx : x ≤ 1) : (tailChange u).Y.val x = u.Y.val x := by
  let v : Test := ⟨fun _ ↦ 1, measurable_const, ⟨1,fun _ ↦ by norm_num⟩⟩
  change u.Y.val x + (Stationary.Solution.responseCut 1.01 1.05 v).val x = _
  rw [Stationary.Solution.responseCut_off _ (fun h ↦ by linarith only [hx,h.1]),add_zero]

theorem change_both (h : 0.05 ≤ u.b) (x : ℝ) (hx : x ∈ Icc u.b 1.05) :
    (Borel.both u.H (tailChange u).Y).val x = (Borel.both u.H u.Y).val x := by
  let H : Test := ⟨u.h,u.primal.meas,u.primal.bdd⟩
  have eq (f : Test) : (Borel.both u.H f).val x =
      (∫ y, u.h y * f.val (y-x)) + ∫ y, u.h y * f.val (x-y) := by
    change read (shift x f) (signed u.h u.primal.integrable) + (right _ f).val x = _
    have t : (right u.H f).val x = ∫ y, u.h y * f.val (x-y) :=
      AtZero.low_eval (f := H) u.primal.integrable f x
    rw [signed_read,t]
    rfl
  rw [eq,eq u.Y]
  congr 1
  · apply integral_congr_ae
    filter_upwards with y
    by_cases k : y ∈ Icc u.b 1
    · rw [change_left _ (by linarith only [k.2,hx.1,h])]
    rw [u.primal.off y k,zero_mul,zero_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases k : y ∈ Icc u.b 1
  · rw [change_left _ (by linarith only [k.1,hx.2,h])]
  rw [u.primal.off y k,zero_mul,zero_mul]

/-- Alterando solo Y se conserva la ecuación corta y se pierde la larga.
    El nuevo frente no satisface el campo second del dominio de la fuente exacta. -/
theorem short_insufficient (d : Domain (exactSource A Z) u) :
    AtZero.Equation (tailChange u) ∧ ¬ Extended (tailChange u) := by
  obtain ⟨_,S⟩ := d.stationary
  obtain ⟨l,r⟩ := Stationary.axis_bounds S.1.start
  have b : 0.05 ≤ u.b := by linarith only [l]
  have e := extended d
  constructor
  · intro x hx
    change x ∈ Icc u.b 1 at hx
    change u.a * (tailChange u).Y.val x + (Borel.both u.H (tailChange u).Y).val x =
      u.W.val x + (right u.P u.W).val x
    rw [change_left _ hx.2,change_both b x ⟨hx.1,hx.2.trans (by norm_num)⟩]
    exact e.base x hx
  intro f
  have h : u.b ≤ 1.05 := by linarith only [r]
  have q := f.response 1.05 ⟨h,by norm_num⟩
  let v : Test := ⟨fun _ ↦ 1, measurable_const, ⟨1,fun _ ↦ by norm_num⟩⟩
  change u.a * (u.Y.val 1.05 + (Stationary.Solution.responseCut 1.01 1.05 v).val 1.05) +
    (Borel.both u.H (tailChange u).Y).val 1.05 =
    u.W.val 1.05 + (right u.P u.W).val 1.05 at q
  rw [Stationary.Solution.responseCut_at _ ⟨by norm_num,le_rfl⟩,
    change_both b _ ⟨h,le_rfl⟩,show v.val 1.05 = 1 from rfl] at q
  linarith only [q,e.response 1.05 ⟨h,by norm_num⟩,S.1.atom_pos]

end Ruler170.Affine
open Ruler170.Affine
#check @extended
#check @short_insufficient
#print axioms extended
#print axioms short_insufficient
