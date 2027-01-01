module

public import Ruler170.CenterLine
public import Ruler170.CenterHighRows
public import Ruler170.CenterEndRows

/-! Acoplamiento de las pendientes con los tres tramos certificados. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Polygon

theorem on_band {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.85) (l : 0.16 ≤ t)
    {a : ℤ} {d : Nodes} {U : Track} (e : Verified (errorT U B a d) [⟨116,185,125⟩]) :
    |read U.seq (1+t) / (10:ℝ)^180 - (coeff a + line d t)| ≤ 0.00125 := by
  have H := accuracy (i := B) (a := a) (d := d) (U := U) (l := 116) (r := 185)
    ht.1 e (by
      rw [edge_end,show edge (tick 116) = 1.16 by norm_num [tick,edge,B],
        show edge (tick 185) = 1.85 by norm_num [tick,edge,B]]
      constructor <;> linarith only [l,ht.2])
  rwa [edge_end] at H

theorem on_last {t : ℝ} (ht : t ∈ Icc (0.85:ℝ) 1.16) :
    |read last.seq t / (10:ℝ)^180 - (coeff Low.fixedTerm + line Low.nodes t)| ≤ 0.00125 := by
  have H := accuracy (i := 0) (a := Low.fixedTerm) (d := Low.nodes) (U := last)
    (l := 85) (r := 116) (t := t) (le_trans (by norm_num) ht.1) End.certified
    (by rw [show edge (tick 85) = 0.85 by norm_num [tick,edge,B],
           show edge (tick 116) = 1.16 by norm_num [tick,edge,B],
           show edge 0 = 0 by norm_num [edge],zero_add]
        exact ht)
  rwa [show edge 0 = 0 by norm_num [edge],zero_add] at H

theorem on_high {t : ℝ} (ht : t ∈ Icc (0.16:ℝ) 0.85) :
    |read high.seq (1+t) / (10:ℝ)^180 - (coeff High.fixedTerm + line High.nodes t)| ≤ 0.00125 :=
  on_band ⟨le_trans (by norm_num) ht.1,ht.2⟩ ht.1 High.certified

theorem on_low {t : ℝ} (ht : t ∈ Icc (0.16:ℝ) 0.85) :
    |read low.seq (1+t) / (10:ℝ)^180 - (coeff Low.fixedTerm + line Low.nodes t)| ≤ 0.00125 :=
  on_band ⟨le_trans (by norm_num) ht.1,ht.2⟩ ht.1 Low.certified

theorem high_const {t : ℝ} (ht : 0.85 ≤ t) : line High.nodes t = line High.nodes 0.85 := by
  have a : High.nodes.all (fun z ↦ decide (z.1 ≤ 8500)) = true := by decide +kernel
  have b : total High.nodes = 0 := by decide +kernel
  have L := linear (d := High.nodes) (fun z hz ↦ of_decide_eq_true (List.all_eq_true.mp a z hz)) ht
  rw [b,show coeff 0 = 0 by norm_num [coeff],zero_mul] at L
  exact sub_eq_zero.mp L

end Polygon

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Polygon.on_high
#check @Polygon.on_low
#check @Polygon.on_last
#check @Polygon.high_const
#print axioms Polygon.on_high
#print axioms Polygon.on_low
#print axioms Polygon.on_last
#print axioms Polygon.high_const
