module

public import Ruler170.SpillBladePay

/-! Cuerda común desde 0,35 y minorante de cola. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Enclose Exact.Short Stationary Stationary.Solution

theorem straight : Chord.check (24*10^43) (62*10^43) 2320 (-219) 4 = true := by
  decide +kernel

theorem late_box : dual.check (40*10^43) B ⟨779000,1350000⟩ 4 = true := by
  decide +kernel

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

theorem line {x : ℝ} (e : x ∈ Icc (0.24:ℝ) 0.62) :
    2.32*x - 0.22 ≤ u.W.val x := by
  have h : x ∈ Icc (0.19:ℝ) 1 := ⟨le_trans (by norm_num) e.1,e.2.trans (by norm_num)⟩
  have a := Chord.cert straight x ⟨(show b₀ ≤ 0.19 by norm_num [b₀]).trans h.1,h.2⟩
    (by simpa only [show edge (24*10^43) = 0.24 by norm_num [edge,B],
      show edge (62*10^43) = 0.62 by norm_num [edge,B]] using e)
  norm_num at a
  linarith only [a,dual_near d h]

theorem late {x : ℝ} (e : x ∈ Icc (0.4:ℝ) 1) :
    0.778 ≤ u.W.val x := by
  have h : x ∈ Icc (0.19:ℝ) 1 := ⟨le_trans (by norm_num) e.1,e.2⟩
  have a := (from_box (Data.cert dual_ok late_box x
    ⟨(show b₀ ≤ 0.19 by norm_num [b₀]).trans h.1,h.2⟩
    (by rwa [edge_end,show edge (40*10^43) = 0.4 by norm_num [edge,B]]))).1
  norm_num at a
  linarith only [a,dual_near d h]

theorem tail {x : ℝ} (h : x ∈ Icc (1:ℝ) 1.11) :
    0.779-3.46*(x-1) ≤ u.W.val x := by
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change _ ≤ S.extension.val x
  have R := S.tail_rise (x := x) ⟨h.1,h.2.trans (by norm_num)⟩
  apply le_of_mul_le_mul_left _ S.1.atom_pos
  have m := mul_le_mul_of_nonneg_right
    (verified_residuals.narrow.toTables.narrow S).1 (sub_nonneg.mpr h.1)
  linarith only [mul_le_mul_of_nonneg_left S.w_end S.1.atom_pos.le,R,h.1,m]

theorem middle (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.35:ℝ) 0.51) :
    0.592 ≤ (u.U k).val t := by
  apply pair_lower
  intro z hz
  have X := line d (x := t-z) ⟨by linarith only [ht.1,hz.2],by linarith only [ht.2,hz.1]⟩
  have Y := line d (x := t+z) ⟨by linarith only [ht.1,hz.1],by linarith only [ht.2,hz.2]⟩
  linarith only [X,Y,ht.1]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.line
#check @Wide.late
#check @Wide.tail
#check @Wide.middle
#print axioms Wide.line
#print axioms Wide.late
#print axioms Wide.tail
#print axioms Wide.middle
