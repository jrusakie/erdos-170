module

public import Ruler170.ShiftModel

/-! Transferencia del error de lectura a las funciones de la fuente exacta. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

theorem sample_high (t : ℝ) :
    Wide.sample Spline.high (1+t) = Gap.approx true forward forward (1+t) := by
  simp only [Gap.approx,Gap.operation,Jets.hNeg_eq,Jets.hPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  rfl

theorem sample_last (t : ℝ) :
    Wide.sample Spline.last t = Gap.approx false dual forward t := by
  simp only [Gap.approx,Gap.operation,Jets.vPos_eq,Jets.hPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  rfl

theorem sample_low (t : ℝ) :
    Wide.sample Spline.low (1+t) =
      Gap.approx true dual forward (1+t) + Gap.approx false dual forward t := by
  simp only [Gap.approx,Gap.operation,Jets.vNeg_eq,Jets.vPos_eq,Jets.hPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  change Jets.read (Jets.mix Jets.vNeg Jets.hPos ++ Jets.shift B (Jets.mix Jets.vPos Jets.hPos))
    (1+t) / (10:ℝ)^180 = _
  rw [Jets.read_add,Jets.read_shift,edge_end,add_sub_cancel_left,add_div]

theorem symm_eq {b : ℝ} {w h : ℝ → ℝ} (W : Piece b w) (H : Piece b h) (t : ℝ) :
    Stationary.symm w h t = Stationary.corr w h t + Jets.conv w h t := by
  have E := W.product H.integrable t
  have D := W.pair_int (H.integrable.comp_sub_left t)
  rw [Stationary.symm,Stationary.corr,Jets.conv,add_comm (∫ x, w x * h (x+t)),
    ← integral_add D E]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [add_comm t x,mul_add]

variable {q : Spline.Data} {j : ℤ}

def Checks (U V : Jets.Track) (q : Spline.Data) (j : ℤ) :=
  Verified (Spline.errorT U B q j) [⟨100,185,10⟩] ∧
  Verified (Spline.errorT V 0 q j) [⟨85,116,10⟩]

theorem Checks.front {U V : Jets.Track} (e : Checks U V q j) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 0.85) :
    |Wide.sample U (1+t) - Spline.model q j t| ≤ 1e-12 := by
  have H := Spline.accuracy ht.1 e.1 (by
    rw [edge_end,show edge (tick 100) = 1 by norm_num [tick,edge,B],
      show edge (tick 185) = 1.85 by norm_num [tick,edge,B]]
    constructor <;> linarith only [ht.1,ht.2])
  rwa [edge_end] at H

theorem Checks.back {U V : Jets.Track} (e : Checks U V q j) {t : ℝ}
    (ht : t ∈ Icc (0.85:ℝ) 1.16) :
    |Wide.sample V t - Spline.model q j t| ≤ 1e-12 := by
  have H := Spline.accuracy (t := t) (le_trans (by norm_num) ht.1) e.2 (by
    rw [show edge (tick 85) = 0.85 by norm_num [tick,edge,B],
      show edge (tick 116) = 1.16 by norm_num [tick,edge,B],
      show edge 0 = 0 by norm_num [edge],zero_add]
    exact ht)
  rwa [show edge 0 = 0 by norm_num [edge],zero_add] at H

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem fit_low (e : Checks Spline.low Spline.last q j) :
    Spline.Accurate (right u.H u.W).val q j := by
  obtain ⟨w,S⟩ := d.stationary
  have W := Gap.dual_entry S
  have H := Gap.primal_entry S
  intro t ht
  rw [right_eq d S ht,seed_corr,symm_eq W.actual H.actual]
  have C := W.conv H (ht.2.trans (by norm_num))
  rcases le_total t 0.85 with l|l
  · have R := e.front ⟨ht.1,l⟩
    rw [sample_low] at R
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp R,abs_le.mp C,
      abs_le.mp (W.corr H (l.trans (by norm_num)))]
  have R := e.back ⟨l,ht.2⟩
  rw [sample_last] at R
  rw [Gap.far_zero W.actual H.actual (by linarith only [l,(begin_bound d).1]),abs_le]
  constructor <;> linarith only [abs_le.mp R,abs_le.mp C]

theorem fit_high (e : Checks Spline.high (Jets.Track.start []) q 0) :
    Spline.Accurate u.phi.val q 0 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := Gap.primal_entry S
  intro t ht
  rw [phi_eq]
  rcases le_total t 0.85 with l|l
  · have R := e.front ⟨ht.1,l⟩
    rw [sample_high] at R
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp R,abs_le.mp (H.corr H (l.trans (by norm_num)))]
  have R := e.back ⟨l,ht.2⟩
  change |(0:ℝ)/10^180 - _| ≤ _ at R
  rw [zero_div] at R
  rw [Gap.far_zero H.actual H.actual (by linarith only [l,(begin_bound d).1])]
  exact R.trans (by norm_num)

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.Checks.front
#check @Shift.Checks.back
#check @Shift.fit_low
#check @Shift.fit_high
#print axioms Shift.Checks.front
#print axioms Shift.Checks.back
#print axioms Shift.fit_low
#print axioms Shift.fit_high
