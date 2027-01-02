module

public import Ruler170.TraceBand

/-!
# Slices of a pair of open cells along a diagonal
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def center (i : Cell) := edge i + dx/2
def bin (u : ℝ) := Ioo (u-dx/2) (u+dx/2)
def zone (u : ℝ) := Ioo (u-dx) (u+dx)
def portion (u s : ℝ) := dx - |s-u|
def band (v s : ℝ) := {x | x-s ∈ bin v}

theorem cell_eq (i : Cell) : cell i = bin (center i) := by
  simp only [cell,center,bin,edge]
  congr 1 <;> ring

theorem shift (i j : Cell) : center i - center j = Band.lag i j := by
  unfold center edge Band.lag
  ring

theorem in_zone {u v x y : ℝ} (a : x ∈ bin u) (b : y ∈ bin v) :
    x-y ∈ zone (u-v) := by
  simp only [bin,zone,mem_Ioo] at *
  constructor <;> linarith

theorem width {u s : ℝ} (p : s ∈ zone u) : 0 < portion u s := by
  show 0 < dx - |s-u|
  apply sub_pos.mpr
  rw [abs_lt]
  exact ⟨by linarith only [p.1],by linarith only [p.2]⟩

theorem band_meas (v s : ℝ) : MeasurableSet (band v s) :=
  (measurable_id.sub_const s) measurableSet_Ioo

theorem section_eq (u v s : ℝ) :
    bin u ∩ band v s =
      Ioo ((u+v+s-portion (u-v) s)/2) ((u+v+s+portion (u-v) s)/2) := by
  ext x
  simp only [bin,band,portion,mem_inter_iff,mem_Ioo,mem_ofPred_eq]
  rcases le_total (u-v) s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    grind
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  grind

theorem one (i : Cell) (F : ℝ → ℝ) : localInt F i = ∫ x in bin (center i), F x := by
  rw [← cell_eq,localInt,intervalIntegral.integral_of_le (strict _).le,
    integral_Ioc_eq_integral_Ioo]
  simp only [cell,edge,Nat.cast_add,Nat.cast_one]

def rectangle (u v : ℝ) (F : ℝ → ℝ → ℝ) := ∫ x in bin u, ∫ y in bin v, F x y

theorem rect_formula (i j : Cell) (F : ℝ → ℝ → ℝ) :
    rect i j F = rectangle (center i) (center j) F / dx := by
  simp only [rect,one,rectangle]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.section_eq
