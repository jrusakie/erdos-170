module

public import Ruler170.SpillWave

/-! Primer escalón del perfil de distancia, antes y después del salto. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem jump {x : ℝ} (e : x ∈ Icc u.b 0.2) : |(wave u).val x| ≤ 0.53 := by
  obtain ⟨w,S⟩ := d.stationary
  have E : x ∈ Icc u.b 1 := ⟨e.1,e.2.trans (by norm_num)⟩
  have H := (S.freeze_info E).1
  have J : max b₀ x ∈ Icc (edge knot) (edge (25*10^43)) := by
    rw [knot_eq,show edge (25*10^43) = 0.25 by norm_num [edge,B]]
    exact ⟨H.1,max_le (by norm_num [b₀]) (e.2.trans (by norm_num))⟩
  have C := (from_box (Data.cert dual_ok trim_box _ H J)).2
  norm_num at C
  exact wave_on d E (le_trans (by norm_num) (v_range _ H).1) (C.trans (by norm_num))

theorem start_wave {x : ℝ} (e : x ∈ Icc (0:ℝ) 0.1602) :
    |(wave u).val x| ≤ 0.641 := by
  rcases le_or_gt u.b x with q|q
  · exact (jump d ⟨q,e.2.trans (by norm_num)⟩).trans (by norm_num)
  have Y := (y_bounds d).left x q
  obtain ⟨w,S⟩ := d.stationary
  have r : |1/u.m - 1/centre| ≤ 3.07e-43 := S.mass_reciprocal
  unfold centre at r
  have W : u.W.val x = 0 := by
    rw [exactSource_eq A Z S d.variation] at d
    rw [d.first]
    exact (S.extension_on e.1 (e.2.trans (by norm_num))).trans
      (S.2.1.off _ (fun j ↦ q.not_ge j.1))
  rw [wave_apply,W,Y,mul_zero,sub_zero,add_zero,abs_le]
  constructor <;> linarith only [abs_le.mp r]

theorem wave800 : Boxed (wave u) 0 0.08 0.641 :=
  fun _ e ↦ start_wave d ⟨e.1,e.2.trans (by norm_num)⟩

theorem totals800 : Totals (wave u) 0.08 0.154959 0.112523 :=
  (Totals.start _).step br0 br800 (wave800 d) (by norm_num) (by norm_num) (by norm_num)

theorem crest800 : Crest (wave u) 0 0.08 0.35 :=
  (Totals.start _).crest br0 br800 (wave800 d) (by norm_num) (by norm_num)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.jump
#check @Wide.start_wave
#check @Wide.totals800
#check @Wide.crest800
#print axioms Wide.jump
#print axioms Wide.start_wave
#print axioms Wide.totals800
#print axioms Wide.crest800
