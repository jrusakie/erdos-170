module

public import Ruler170.SpillContract

/-! Dos normalizaciones de entrada en un intervalo fijo. La inferior se refleja. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

def pad := Icc (0.05:ℝ) 1.11
def left (b : ℝ) (f : Test) (x : ℝ) :=
  pad.indicator (fun z ↦ (√(Borel.weight b z))⁻¹) x * f.val x
def rightSide (b : ℝ) (f : Test) (x : ℝ) :=
  pad.indicator (fun z ↦ √(Borel.weight b z)) x * f.val x

theorem left_signal (b : ℝ) (f : Test) : Signal (left b f) := by
  have E : Continuous fun z ↦ √(Borel.weight b z) := by unfold Borel.weight; fun_prop
  exact times (restricted (E.inv₀ (fun t ↦ (sqrt_pos_of_pos (weight_pos _ t)).ne'))) (Borel.good f)

theorem right_signal (b : ℝ) (f : Test) : Signal (rightSide b f) := by
  have E : Continuous fun z ↦ √(Borel.weight b z) := by unfold Borel.weight; fun_prop
  exact times (restricted E) (Borel.good f)

def turn (f : ℝ → ℝ) (x : ℝ) := f (-x)

theorem turn_signal {f : ℝ → ℝ} (h : Signal f) : Signal (turn f) :=
  ⟨h.good.comp measurable_neg,h.first.comp_neg⟩

theorem turn_weight (f : ℝ → ℝ) : Spectral.weight (turn f) = Spectral.weight f :=
  integral_neg_eq_self (fun x ↦ f x ^ 2) volume

variable {b w x : ℝ} (hb : 0.16 ≤ b) (hw : w ≤ 0.055)
  (hx : x ∈ Icc (b-w) (1+w))

include hb hw hx in
theorem in_pad {z : ℝ} (hz : z ∈ Icc (-w) w) : x-z ∈ pad :=
  ⟨by linarith only [hb,hw,hx.1,hz.2],by linarith only [hw,hx.2,hz.1]⟩

include hb hw hx in
theorem right_action {μ : Measure ℝ} (a : Shares.confined w μ) (g : Test) :
    spread (tuned 2 μ) (rightSide b g) x = √(Borel.weight b x) * spread μ g.val x := by
  rw [spread,tuned_apply,spread,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [a] with z hz
  rw [rightSide,indicator_of_mem (in_pad hb hw hx hz),root_shift,← mul_assoc,← mul_assoc,← exp_add]
  simp

include hb hw hx in
theorem left_action {μ : Measure ℝ} (a : Shares.confined w μ)
    (e : μ.map Neg.neg = μ) (f : Test) :
    spread (tuned 2 μ) (turn (left b f)) (-x) =
      (√(Borel.weight b x))⁻¹ * spread μ f.val x := by
  rw [spread,tuned_apply,spread,← integral_const_mul]
  have E := integral_map (μ := μ) measurable_neg.aemeasurable
    (f := fun z ↦ exp (2*z) * turn (left b f) (-x-z))
    ((show Measurable fun z : ℝ ↦ exp (2*z) by fun_prop).mul
      ((turn_signal (left_signal b f)).good.meas.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
  rw [e] at E
  refine E.trans (integral_congr_ae ?_)
  filter_upwards [a] with z hz
  rw [turn,show -(-x- -z) = x-z by ring,left,indicator_of_mem (in_pad hb hw hx hz),root_shift,
    show 2*(-z) = -2*z by ring,mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',
    one_mul]

variable {k : Tilt} (p : Profiles k)

include hb in
theorem both_actions (ev : p.Even) (f g : Test) (i : Fin 2)
    (a : x ∈ Icc (b-p.width) (1+p.width)) :
    contours p b f g i x =
      turn (products p.T (turn (left b f)) i) x + products p.T (rightSide b g) i x := by
  have n := p.fits i
  have e := ev i
  simp only [contours,Pi.add_apply,indicator_of_mem a,products,Profiles.T,phased,Factor.apply,
    Pi.sub_apply,show ∀ h : ℝ → ℝ, turn h x = h (-x) from fun _ ↦ rfl,
    left_action hb p.cap a n.1 e.1,left_action hb p.cap a n.2 e.2,
    right_action hb p.cap a n.1,right_action hb p.cap a n.2,mul_sub]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.left_action
#check @Wide.right_action
#check @Wide.both_actions
#print axioms Wide.left_action
#print axioms Wide.right_action
#print axioms Wide.both_actions
