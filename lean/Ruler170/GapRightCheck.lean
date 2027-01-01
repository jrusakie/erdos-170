module

public import Ruler170.GapRightMajorant

/-! Cota desde el nudo móvil, incluida la franja congelada a la izquierda de b₀. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

theorem right_check : RightMajorant.check 14 = true := by decide +kernel

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem w_major {x : ℝ} (h : x ∈ Icc u.b 0.3202) :
    u.W.val x ≤ 0.16193 + 2.01*(x-u.b) + 5.2*(x-u.b)^2 := by
  obtain ⟨w,S⟩ := d.stationary
  have g : x ∈ Icc u.b 1 := ⟨h.1,h.2.trans (by norm_num)⟩
  have b : u.b < b₀ := sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1
  have f : max b₀ x ∈ Icc b₀ 0.3202 :=
    ⟨le_max_left _ _,max_le (by norm_num [b₀]) h.2⟩
  have a := RightMajorant.cert right_check f
  have e : max b₀ x - b₀ ≤ x-u.b := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [h.1]) (by linarith only [b])
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change S.extension.val x ≤ _
  rw [S.extension_on (S.1.start_pos.le.trans h.1) g.2]
  unfold RightMajorant.bound at a
  linarith only [a,e,pow_le_pow_left₀ (sub_nonneg.mpr f.1) e 2,(abs_le.mp (S.w_close x g)).2]

theorem y_major {x : ℝ} (h : x ∈ Icc u.b 0.3202) : -(u.β*u.Y.val x) ≤ 0.037279 := by
  have a : |u.Y.val x| ≤ 6.001 := by
    rcases le_total x 0.27 with q|q
    · have r := (near_boxes d ⟨h.1,q⟩).2
      exact abs_le.mpr ⟨r.1,r.2.trans (by norm_num)⟩
    exact (middle_abs d ⟨q,h.2.trans (by norm_num)⟩).trans (by norm_num)
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact (mul_le_mul (beta_cap d) a (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.right_check
#check @Gap.w_major
#check @Gap.y_major
#print axioms Gap.right_check
#print axioms Gap.w_major
#print axioms Gap.y_major
