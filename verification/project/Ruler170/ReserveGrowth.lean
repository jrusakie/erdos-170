module

public import Ruler170.ReserveOrigin
public import Ruler170.ReserveDPRows
public import Ruler170.ReserveDJRows

/-! Dos certificados de crecimiento con anclaje en el extremo inicial. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Jets Gap Gap.Curve

theorem growth {m : ℤ} {U : Track} {n : ℕ} {u w : Train} {g d : Pulse}
    (hu : edge n ≤ 0.271)
    (hu' : (cropRow U n).test (u ++ w) = true)
    (h : (equalCaps m).scan Caps.origin u g = true)
    (l : (equalCaps m).scan g w d = true)
    (k : (u ++ w).length ≤ 1000)
    (last : xstart+n < d.1)
    (t : xstart < (w.headD Caps.origin).1)
    (e : g.1 = xstart) (f : g.2.head? = some (m-10^130*10^130)) {x : ℝ} (hx : x ∈ Icc 0 (edge n)) :
    valAt U x - valAt U 0 ≤ 2e260 := by
  have P := (abs_le.mp (box_of_scan hu hu' ((equalCaps m).concat h l) k last x hx)).2
  obtain ⟨j,s⟩ := g
  change j = xstart at e
  subst j
  cases s with
  | nil => simp at f
  | cons a r =>
    change some a = _ at f
    replace f := Option.some.inj f
    subst a
    cases w with
    | nil => exact False.elim ((by decide +kernel : ¬ xstart < Caps.origin.1) t)
    | cons b w =>
      have q := (abs_le.mp (row_seed hu' h l
        (by rw [List.length_append] at k; omega) t)).1
      norm_num at q
      linarith only [P,q]
theorem DP.gain {x : ℝ} (h : x ∈ Icc 0 0.11) :
    valAt DP.row x - valAt DP.row 0 ≤ 2e260 := by
  have E : edge DP.stopAt = 0.11 := by norm_num [edge,DP.stopAt,B]
  exact growth (m := DP.height) (n := DP.stopAt) (g := DP.midPulse)
    (d := DP.finalPulse) (u := DP.front) (w := DP.back)
    (by rw [E]; norm_num) DP.arithmetic DP.initial DP.rest DP.small DP.last
    DP.first rfl (by decide +kernel) (by rwa [E])

theorem DJ.gain {x : ℝ} (h : x ∈ Icc 0 0.16) :
    valAt DJ.row x - valAt DJ.row 0 ≤ 2e260 := by
  have E : edge DJ.stopAt = 0.16 := by norm_num [edge,DJ.stopAt,B]
  exact growth (m := DJ.height) (n := DJ.stopAt) (g := DJ.midPulse)
    (d := DJ.finalPulse) (u := DJ.front) (w := DJ.back)
    (by rw [E]; norm_num) DJ.arithmetic DJ.initial DJ.rest DJ.small DJ.last
    DJ.first rfl (by decide +kernel) (by rwa [E])

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.growth
#check @Reserve.DP.gain
#check @Reserve.DJ.gain
#print axioms Reserve.growth
#print axioms Reserve.DP.gain
#print axioms Reserve.DJ.gain
