module

public import Ruler170.TreeFirstSeries

/-!
# Both residual tests for the first sector

The point x = 1/10 belongs to the second interval, with the
zero value of the window. We also prove the left trace there.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.First
open Phases

private theorem high10 : Bound topSum 100 topRight 10 30 :=
  grid_sound (a := 10) (n := 20) (by decide) (by decide +kernel)

private theorem high30 : Bound topSum 100 topRight 30 50 :=
  grid_sound (a := 30) (n := 20) (by decide) (by decide +kernel)

private theorem high50 : Bound topSum 100 topRight 50 70 :=
  grid_sound (a := 50) (n := 20) (by decide) (by decide +kernel)

private theorem high70 : Bound topSum 100 topRight 70 90 :=
  grid_sound (a := 70) (n := 20) (by decide) (by decide +kernel)

private theorem high90 : Bound topSum 100 topRight 90 100 :=
  grid_sound (a := 90) (n := 10) (by decide) (by decide +kernel)

private theorem high_bound : Bound topSum 100 topRight 10 100 :=
  ((((high10.join high30).join high50).join high70).join high90)

private theorem low0 : Bound bottomSum 100 bottom 0 20 :=
  grid_sound (a := 0) (n := 20) (by decide) (by decide +kernel)

private theorem low20 : Bound bottomSum 100 bottom 20 40 :=
  grid_sound (a := 20) (n := 20) (by decide) (by decide +kernel)

private theorem low40 : Bound bottomSum 100 bottom 40 60 :=
  grid_sound (a := 40) (n := 20) (by decide) (by decide +kernel)

private theorem low60 : Bound bottomSum 100 bottom 60 80 :=
  grid_sound (a := 60) (n := 20) (by decide) (by decide +kernel)

private theorem low80 : Bound bottomSum 100 bottom 80 100 :=
  grid_sound (a := 80) (n := 20) (by decide) (by decide +kernel)

private theorem low_bound : Bound bottomSum 100 bottom 0 100 :=
  ((((low0.join low20).join low40).join low60).join low80)

theorem primary_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    -0.011 ≤ (left 0.1).val x + primary x := by
  have E := top_eq x
  by_cases h : x < 0.1
  · have u := grid_sound (by decide : 0 < 100) initial
    have e := u x (by norm_num [mem_Icc,node]; exact ⟨hx.1,by linarith⟩)
    have m : (left 0.1).val x = 1 :=
      Set.indicator_of_mem (show x ∈ Ico (0:ℝ) 0.1 from ⟨hx.1,h⟩) (fun _ ↦ (1:ℝ))
    rw [m]
    norm_num [topRight,topLeft] at E e
    linarith only [E,e]
  have e := high_bound x (by norm_num [mem_Icc,node]; exact ⟨by linarith,hx.2⟩)
  have m : (left 0.1).val x = 0 :=
    Set.indicator_of_notMem (show x ∉ Ico (0:ℝ) 0.1 from fun he ↦ h he.2) (fun _ ↦ (1:ℝ))
  rw [m]
  linarith only [E,e]

theorem secondary_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    -4.15 ≤ secondary x := by
  have e := low_bound x (by simpa [node] using hx)
  linarith only [bottom_eq x,e]

end Ruler170.Branches.Trees.First

open Ruler170.Branches.Trees.First
#check @primary_bound
#check @secondary_bound
#print axioms primary_bound
#print axioms secondary_bound
