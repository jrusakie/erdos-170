module

public import Ruler170.NearSlab

/-! Unión de las piezas y recuento en toda la ventana ampliada. -/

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

def lowerEdge := RawPrice.Line.fixed (B/20)
def upperEdge := RawPrice.Line.fixed (111*B/100)

theorem limitsNear (t : ℝ) :
    lowerEdge.value t = 0.05 ∧ upperEdge.value t = 1.11 := by
  norm_num [lowerEdge,upperEdge,RawPrice.Line.fixed_eq,edge,B]

def links (s : Setup) (j : Kind) (l r : ℕ) : RawPrice.Line → Cells → Bool
  | u,[] => decide (u.offset = upperEdge.offset ∧ u.slope = upperEdge.slope)
  | u,(w,v)::ps => valid w s j l r u v && links s j l r v ps

def allCells (s : Setup) (j : Kind) : RawPrice.Line → Cells → Bundle
  | _,[] => 0
  | u,(w,v)::ps => amount w s j u v + allCells s j v ps

theorem union_cells {s : Setup} {j : Kind} {l r : ℕ} {u : RawPrice.Line} {ps : Cells} (e : links s j l r u ps = true)
    {t : ℝ} (ht : t ∈ Icc (site l) (site r)) :
    IntervalIntegrable (fun x ↦ density s t x j) volume (u.value t) (upperEdge.value t) ∧
    (interp t).read (allCells s j u ps) = units *
      (∫ x in u.value t..upperEdge.value t, density s t x j) := by
  induction ps generalizing u with
  | nil =>
    rw [links,decide_eq_true_eq] at e
    have H : u.value t = upperEdge.value t := by rw [RawPrice.Line.formula,RawPrice.Line.formula,e.1,e.2]
    rw [H,allCells,Meaning.nil,intervalIntegral.integral_same,mul_zero]
    exact ⟨IntervalIntegrable.refl,rfl⟩
  | cons p ps ih =>
    obtain ⟨w,v⟩ := p
    rw [links,Bool.and_eq_true] at e
    obtain ⟨a,b⟩ := cell_integral s j e.1 ht
    obtain ⟨c,d⟩ := ih e.2
    refine ⟨a.trans c,?_⟩
    rw [allCells,Meaning.add,b,d,← mul_add,intervalIntegral.integral_add_adjacent_intervals a c]

theorem sum_area {s : Setup} {j : Kind} {l r : ℕ} {ps : Cells} (e : links s j l r lowerEdge ps = true)
    {t : ℝ} (ht : t ∈ Icc (site l) (site r)) :
    IntegrableOn (fun x ↦ density s t x j) window ∧
    (interp t).read (allCells s j lowerEdge ps) = units * areaAt s j t := by
  obtain ⟨H,D⟩ := union_cells e ht
  have P : (0.05:ℝ) ≤ 1.11 := by norm_num
  rw [(limitsNear t).1,(limitsNear t).2] at H D
  rw [areaAt,window,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le P]
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le P).mp H,D⟩

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.union_cells
#check @NearPrice.sum_area
#print axioms NearPrice.union_cells
#print axioms NearPrice.sum_area
