module

public import Ruler170.RawSlab

/-! Suma de las primitivas hasta el último extremo de la ventana. -/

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

abbrev Cells := List (Segment × Line)

def linked (s : Setup) (l r : ℕ) : Line → Cells → Bool
  | u,[] => decide (u.offset = rightEdge.offset ∧ u.slope = rightEdge.slope)
  | u,(w,v)::ps => w.check s l r u v && linked s l r v ps

def total (s : Setup) : Line → Cells → Bundle
  | _,[] => 0
  | u,(w,v)::ps => w.amount s u v + total s v ps

theorem joined {s : Setup} {l r : ℕ} {u : Line} {ps : Cells} (e : linked s l r u ps = true)
    {t : ℝ} (ht : t ∈ Icc (site l) (site r)) :
    IntervalIntegrable (fun x ↦ s.target t x ^ 2) volume (u.value t) (rightEdge.value t) ∧
    (interp t).read (total s u ps) = scaleN *
      (∫ x in u.value t..rightEdge.value t, s.target t x ^ 2) := by
  induction ps generalizing u with
  | nil =>
    rw [linked,decide_eq_true_eq] at e
    have H : u.value t = rightEdge.value t := by rw [Line.formula,Line.formula,e.1,e.2]
    rw [H,total,Meaning.nil,intervalIntegral.integral_same,mul_zero]
    exact ⟨IntervalIntegrable.refl,rfl⟩
  | cons p ps ih =>
    obtain ⟨w,v⟩ := p
    rw [linked,Bool.and_eq_true] at e
    obtain ⟨a,b⟩ := Segment.integral s e.1 ht
    obtain ⟨c,d⟩ := ih e.2
    refine ⟨a.trans c,?_⟩
    rw [total,Meaning.add,b,d,← mul_add,intervalIntegral.integral_add_adjacent_intervals a c]

theorem total_area {s : Setup} {l r : ℕ} {ps : Cells} (e : linked s l r leftEdge ps = true)
    {t : ℝ} (ht : t ∈ Icc (site l) (site r)) :
    IntegrableOn (fun x ↦ s.target t x ^ 2) box ∧
    (interp t).read (total s leftEdge ps) = scaleN * area (s.target t) := by
  obtain ⟨H,D⟩ := joined e ht
  have P : (0.1:ℝ) ≤ 1.055 := by norm_num
  rw [(limits t).1,(limits t).2] at H D
  rw [area,box,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P]
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le P).mp H,D⟩

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.joined
#check @RawPrice.total_area
#print axioms RawPrice.joined
#print axioms RawPrice.total_area
