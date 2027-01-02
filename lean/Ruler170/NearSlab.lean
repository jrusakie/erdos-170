module

public import Ruler170.NearRows

/-! Integración en cada franja móvil para cualquiera de los tres integrandos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice

open RawPrice.Bundle

def valid (w : Segment) (s : Setup) (j : Kind) (l r : ℕ) (u v : RawPrice.Line) :=
  u.before v l r && w.active l r u v && fits 0 (form s w j)

def amount (w : Segment) (s : Setup) (j : Kind) (u v : RawPrice.Line) :=
  primitive u.word v.word 0 (form s w j)

def units : ℤ := volumeN * factorN^2

theorem factor_ne : (factorN:ℝ) ≠ 0 := by norm_num [factorN,denom]

theorem units_pos : (0:ℝ) < units := by
  rw [units,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  exact mul_pos volume_pos (sq_pos_of_ne_zero factor_ne)

variable {l r : ℕ} {u v : RawPrice.Line} {t x : ℝ} {w : Segment}

theorem correct (s : Setup) (j : Kind) (e : w.active l r u v = true)
    (ht : t ∈ Icc (site l) (site r)) (hx : x ∈ Ioo (u.value t) (v.value t)) :
    (interp t).val (form s w j) x = (factorN:ℝ)^2 * density s t x j := by
  simp only [Segment.active,Bool.and_eq_true] at e
  have E := contained e.1.1 ht hx
  have H := contained (x := x-t) e.1.2 ht (by
    simp only [RawPrice.Line.shift_eq,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact ⟨sub_lt_sub_right hx.1 _,sub_lt_sub_right hx.2 _⟩)
  have G := contained (x := x+t) e.2 ht (by
    simp only [RawPrice.Line.shift_eq,Int.cast_one,one_mul]
    exact ⟨add_lt_add_left hx.1 _,add_lt_add_left hx.2 _⟩)
  exact form_read s j E H G

theorem cell_integral (s : Setup) (j : Kind) (e : valid w s j l r u v = true)
    (ht : t ∈ Icc (site l) (site r)) :
    IntervalIntegrable (fun x ↦ density s t x j) volume (u.value t) (v.value t) ∧
    (interp t).read (amount w s j u v) = units *
      (∫ x in u.value t..v.value t, density s t x j) := by
  simp only [valid,Bool.and_eq_true] at e
  have p := u.ordered v e.1.1 ht
  have ae : (fun x ↦ (interp t).val (form s w j) x) =ᵐ[volume.restrict (Icc (u.value t) (v.value t))]
      (fun x ↦ (factorN:ℝ)^2 * density s t x j) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ m ↦ correct s j e.1.2 ht m
  have f := (interp t).continuous (form s w j)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le p]
    have J := (f.integrableOn_Icc (a := u.value t) (b := v.value t)).congr ae
    have H := J.const_mul (((factorN:ℝ)^2)⁻¹)
    simpa only [IntegrableOn,inv_mul_cancel_left₀ (pow_ne_zero 2 factor_ne)] using H
  rw [amount,primitive_eq _ _ _ _ _ e.2]
  change (volumeN:ℝ) * (∫ x in u.value t..v.value t, x^0 * (interp t).val (form s w j) x) = _
  simp only [pow_zero,one_mul]
  rw [intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,integral_congr_ae ae,
    integral_const_mul,units,Int.cast_mul,Int.cast_natCast,Int.cast_pow,mul_assoc]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.correct
#check @NearPrice.cell_integral
#print axioms NearPrice.correct
#print axioms NearPrice.cell_integral
