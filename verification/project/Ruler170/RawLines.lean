module

public import Ruler170.RawSegment

/-! Orden de los extremos móviles a partir de las dos comparaciones en los bordes. -/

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

structure Line where
  offset : ℤ
  slope : ℤ

namespace Line
variable (a b : Line)

def shift (e : ℤ) : Line := ⟨a.offset,a.slope + e⟩
def fixed (x : ℕ) : Line := ⟨x,0⟩
def word := int a.offset + int (a.slope*B) * variableT
def value (t : ℝ) := (interp t).read a.word / B
def sample (j : ℕ) := 2*a.offset + j*a.slope
def before (l r : ℕ) := decide (a.sample l ≤ b.sample l ∧ a.sample r ≤ b.sample r)

theorem formula (t : ℝ) : a.value t = (a.offset:ℝ)/B + a.slope*t := by
  rw [value,word,Meaning.add,Meaning.mul,int_eq,int_eq,variable_eq,Int.cast_mul,Int.cast_natCast]
  have z := base_pos
  field_simp

theorem fixed_eq (i : ℕ) (t : ℝ) : (fixed i).value t = edge i := by
  simp [formula,fixed,edge]

theorem shift_eq (e : ℤ) (t : ℝ) : (a.shift e).value t = a.value t + e*t := by
  simp [formula,shift]
  ring

theorem sample_eq (i : ℕ) : (a.sample i : ℝ) = twice*a.value (site i) := by
  rw [sample,formula,site,twice]
  push_cast
  have E := base_pos
  field_simp

theorem ordered {l r : ℕ} (e : a.before b l r = true)
    {t : ℝ} (h : t ∈ Icc (site l) (site r)) : a.value t ≤ b.value t := by
  have P (i : ℕ) (w : a.sample i ≤ b.sample i) : a.value (site i) ≤ b.value (site i) := by
    apply (mul_le_mul_iff_right₀ twice_pos).mp
    rw [← sample_eq,← sample_eq]
    exact_mod_cast w
  rw [before,decide_eq_true_eq] at e
  have A := P l e.1
  have Z := P r e.2
  rw [formula,formula] at A Z ⊢
  rcases le_total (a.slope:ℝ) b.slope with m|m
  · linarith only [A,mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr h.1)]
  linarith only [Z,mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr h.2)]

end Line

def leftEdge := Line.fixed (B/10)
def rightEdge := Line.fixed (1055*B/1000)

theorem limits (t : ℝ) :
    leftEdge.value t = 0.1 ∧ rightEdge.value t = 1.055 := by
  norm_num [leftEdge,rightEdge,Line.fixed_eq,edge,B]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Line.ordered
#check @RawPrice.Line.shift_eq
#check @RawPrice.limits
#print axioms RawPrice.Line.ordered
#print axioms RawPrice.Line.shift_eq
#print axioms RawPrice.limits
