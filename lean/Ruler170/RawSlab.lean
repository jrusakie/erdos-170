module

public import Ruler170.RawPieces

/-! Validación de cada tramo abierto, incluidos los dos desplazamientos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice.Bundle

def Segment.active (w : Segment) (l r : ℕ) (u v : Line) :=
  contain l r u v w.i && contain l r (u.shift (-1)) (v.shift (-1)) w.j &&
    contain l r (u.shift 1) (v.shift 1) w.k

def Segment.square (w : Segment) (s : Setup) := (w.row s).times (w.row s)

def Segment.check (w : Segment) (s : Setup) (l r : ℕ) (u v : Line) :=
  u.before v l r && w.active l r u v && fits 0 (w.square s)

def Segment.amount (w : Segment) (s : Setup) (u v : Line) :=
  primitive u.word v.word 0 (w.square s)

def scaleN : ℤ := volumeN * unitDen^2

theorem unit_nonzero : (unitDen:ℝ) ≠ 0 := by norm_num [unitDen,denom]

theorem scale_pos : (0:ℝ) < scaleN := by
  rw [scaleN,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  exact mul_pos volume_pos (sq_pos_of_ne_zero unit_nonzero)

variable {l r : ℕ} {u v : Line} {t x : ℝ} {w : Segment}

theorem Segment.correct (s : Setup) (e : w.active l r u v = true)
    (ht : t ∈ Icc (site l) (site r)) (hx : x ∈ Ioo (u.value t) (v.value t)) :
    (interp t).val (w.square s) x = (unitDen:ℝ)^2 * (s.target t x)^2 := by
  simp only [active,Bool.and_eq_true] at e
  have E := contained e.1.1 ht hx
  have H := contained (x := x-t) e.1.2 ht (by
    simp only [Line.shift_eq,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact ⟨sub_lt_sub_right hx.1 _,sub_lt_sub_right hx.2 _⟩)
  have G := contained (x := x+t) e.2 ht (by
    simp only [Line.shift_eq,Int.cast_one,one_mul]
    exact ⟨add_lt_add_left hx.1 _,add_lt_add_left hx.2 _⟩)
  have P := piece_eval E s.f s.u
  have Q := piece_eval E s.g s.v
  rw [square,Meaning.val_times,w.read s t x P.1 Q.1 (piece_eval H s.f s.u).1
    (piece_eval G s.g s.v).1 P.2 Q.2,← sq,mul_pow]

theorem Segment.integral (s : Setup) (e : w.check s l r u v = true)
    (ht : t ∈ Icc (site l) (site r)) :
    IntervalIntegrable (fun x ↦ s.target t x ^ 2) volume (u.value t) (v.value t) ∧
    (interp t).read (w.amount s u v) = scaleN *
      (∫ x in u.value t..v.value t, s.target t x ^ 2) := by
  simp only [check,Bool.and_eq_true] at e
  have p := u.ordered v e.1.1 ht
  have ae : (fun x ↦ (interp t).val (w.square s) x) =ᵐ[volume.restrict (Icc (u.value t) (v.value t))]
      (fun x ↦ (unitDen:ℝ)^2 * (s.target t x)^2) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ m ↦ correct s e.1.2 ht m
  have f := (interp t).continuous (w.square s)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le p]
    have J := (f.integrableOn_Icc (a := u.value t) (b := v.value t)).congr ae
    have H := J.const_mul (((unitDen:ℝ)^2)⁻¹)
    simpa only [IntegrableOn,inv_mul_cancel_left₀ (pow_ne_zero 2 unit_nonzero)] using H
  rw [amount,primitive_eq _ _ _ _ _ e.2]
  change (volumeN:ℝ) * (∫ x in u.value t..v.value t, x^0 * (interp t).val (w.square s) x) = _
  simp only [pow_zero,one_mul]
  rw [intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,integral_congr_ae ae,
    integral_const_mul,scaleN,Int.cast_mul,Int.cast_natCast,Int.cast_pow,mul_assoc]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Segment.correct
#check @RawPrice.Segment.integral
#print axioms RawPrice.Segment.correct
#print axioms RawPrice.Segment.integral
