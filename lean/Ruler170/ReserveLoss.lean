module

public import Ruler170.ReserveArea

/-! Cota proporcional a la varianza para la parte negativa de la deuda. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Gap

theorem debit {b c : ℝ} {m : X} {g : Test} (p : 0 ≤ c) (a : ∀ x, 0 ≤ g.val x)
    (h : Positive (m+c • density b g)) :
    negative m ≤ c * read g (frontArea b) := by
  obtain ⟨s,t,E⟩ := (Worst.maximum m).1
  have P := h (Branches.window s t)
    (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have L := (Positive.density (b := b) (f := g) (fun x _ ↦ a x))
    (fixed 1 - Branches.window s t) (fun x ↦ by
      change 0 ≤ 1 - s.indicator (fun _ ↦ (1:ℝ)) x
      by_cases i : x ∈ s <;> simp [i])
  have F : read (fixed 1) (density b g) = read g (frontArea b) := by
    rw [density,signed_read]
    simp only [fixed_val,mul_one,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]
    rfl
  rw [Affine.add,Affine.scale] at P
  rw [read_sub,F] at L
  linarith only [P,E,mul_nonneg p L]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem area_mean (v : u.V ≤ 0.00001622) (k : Tilt) :
    read (allowance u k) (frontArea u.b) ≤ 0.02515*(moment k/2) := by
  rw [allowance,read_mean]
  have e := integral_map (μ := k.K) measurable_neg.aemeasurable
    (f := negSquare) (by unfold negSquare; fun_prop)
  rw [k.symm,half k.symm (square_int k)] at e
  have i : Integrable (fun z ↦ negSquare (-z)) k.K := by
    refine (square_int k).mono' (by unfold negSquare; fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (negSquare_nonneg _)]
    exact (le_add_of_nonneg_left (negSquare_nonneg z)).trans_eq (negSquare_add z)
  rw [Gap.moment,e,← integral_const_mul]
  exact integral_mono_ae ((Borel.good _).integrable _) (i.const_mul _)
    (k.band.mono fun _ h ↦ conditional_area d v h.2)

theorem loss_bound (v : u.V ≤ 0.00001622) {k : Tilt} (r : moment k ≤ 12.74*u.V)
    (h : u.β ≤ 0) : negative (u.debt k) / u.A ≤ 34.8*(-u.β)*u.V := by
  have p := neg_nonneg.mpr h
  have q := law_pos d
  have T := debit (by positivity : 0 ≤ -u.β*135) (allowance_pos u k) (corrected d k h)
  have E := T.trans (mul_le_mul_of_nonneg_left (area_mean d v k) (by positivity))
  rw [div_le_iff₀ (by linarith only [d.A.1] : 0 < u.A)]
  linarith only [E,mul_le_mul_of_nonneg_left r p,mul_le_mul_of_nonneg_left
    d.A.1 (mul_nonneg p q),mul_nonneg p q]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.debit
#check @Reserve.area_mean
#check @Reserve.loss_bound
#print axioms Reserve.debit
#print axioms Reserve.area_mean
#print axioms Reserve.loss_bound
