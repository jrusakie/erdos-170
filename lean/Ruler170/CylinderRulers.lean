module

public import Ruler170.CylinderBound
public import Ruler170.Limit

/-!
# A uniform one-mark loss for the original ruler function

The case N = 0 is included. Zero distances are witnessed by the
same mark in both positions, independently of natural subtraction.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

open Erdos170 SparseRulers.Reference Real

theorem on_ruler {n : ℕ} {A : Finset ℕ} (a : A ∈ PerfectRulersLengthN n) :
    Counts n 1 (fun i : A ↦ i.val) := by
  obtain ⟨H,_⟩ := (membership n A).mp a
  refine ⟨fun i ↦ H.1 _ i.property,fun d hd ↦ ?_⟩
  unfold Histogram.multiplicity
  apply card_pos.mpr
  rcases Nat.eq_zero_or_pos d with rfl|e
  · have z := (endpoints a).1
    exact ⟨(⟨0,z⟩,⟨0,z⟩),mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  obtain ⟨x,hx,hy⟩ := H.2 d e hd
  exact ⟨(⟨x+d,hy⟩,⟨x,hx⟩),mem_filter.mpr ⟨mem_univ _,by simp⟩⟩

theorem ordinary (n : ℕ) :
    rulerConstant ≤ ((Erdos170.F n:ℝ) + 1) / √((n:ℝ)+1) := by
  have E : Erdos170.F n ∈ (PerfectRulersLengthN n).image Finset.card := min'_mem _ _
  obtain ⟨A,H,M⟩ := mem_image.mp E
  have U := bound (on_ruler H) (by decide)
  simpa only [Fintype.card_coe,M,Nat.cast_one,Real.sqrt_one,div_one] using U

theorem two : rulerConstant ≤ 2 := by
  have H := ordinary 0
  simpa only [at_zero,Nat.cast_one,Nat.cast_zero,zero_add,Real.sqrt_one,div_one,one_add_one_eq_two]
    using H

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.ordinary
