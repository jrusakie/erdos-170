module

public import Ruler170.GapCorrelation

/-! Identidad del pago para todo t no negativo y su restricción a la primera ventana. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

def increment (u : Front) : Test := Borel.slice u.ref (mean u.law u.adjusted) - D u

def changeLaw (u : Front) (k : Tilt) := ∫ s, (increment u).val s ∂k.K

def changeStep (u : Front) (k : Tilt) (t : ℝ) :=
  ∫ s, (R u).val s - (R u).val (s+t) ∂k.K

def tailPay (u : Front) (k : Tilt) (t : ℝ) :=
  u.shape.val 1 * dot (u.upper k).val (backTest t).val

def crossing (u : Front) (k : Tilt) (t : ℝ) :=
  u.A * (mean u.law (mean k.K u.adjusted)).val t + u.A * (mean u.law (u.low k)).val t

def supPay (u : Front) (k : Tilt) (t : ℝ) :=
  u.γ * (ceiling (u.loss k) (Ioc 0 t) + (u.U k).val t)

theorem increment_eq (u : Front) (s : ℝ) :
    (increment u).val s = (∫ z, (D u).val (z+s) ∂u.law) - (D u).val s := by
  rw [increment,sub_val,slice_mean]
  rfl

theorem change_law (u : Front) (k : Tilt) :
    changeLaw u k = read (mean u.law (mean k.K u.adjusted)) u.ref -
      ∫ s, (D u).val s ∂k.K := by
  rw [Means.exchange,read_mean,changeLaw,increment]
  simp only [sub_val]
  exact integral_sub ((Borel.good _).integrable _) ((Borel.good _).integrable _)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem formula (k : Tilt) {t : ℝ} (ht : 0 ≤ t) :
    u.gapValue k t = changeLaw u k + changeStep u k t - tailPay u k t -
      crossing u k t - supPay u k t := by
  rw [Front.gapValue,before_eq d,change_law,changeStep,← average_rise u k ht,
    tailPay,crossing,supPay]
  ring

theorem sup_small (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.05) : supPay u k t = 0 := by
  have E : ceiling (u.loss k) (Ioc 0 t) = 0 := by
    refine le_antisymm (least le_rfl (fun x hx ↦ ?_)) (ceiling_pos _ _)
    exact (loss_zero d k (hx.2.trans ht.2)).le
  rw [supPay,E,U_zero d k (by rw [abs_of_nonneg ht.1]; exact ht.2),add_zero,mul_zero]

theorem formula_small (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.05) :
    u.gapValue k t = changeLaw u k + changeStep u k t - tailPay u k t - crossing u k t := by
  rw [formula d k ht.1,sup_small d k ht,sub_zero]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.increment_eq
#check @Gap.change_law
#check @Gap.formula
#check @Gap.formula_small
#print axioms Gap.increment_eq
#print axioms Gap.change_law
#print axioms Gap.formula
#print axioms Gap.formula_small
