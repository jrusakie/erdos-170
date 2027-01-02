module

public import Ruler170.LawKernel

/-! La parte antisimétrica de la densidad basta para el error cuadrático del salto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

def Contact (κ : ℝ → ℝ) (C E : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 0.05, ∀ y ∈ Icc (0:ℝ) 0.05,
    κ (x-y) - κ (x+y) ≤ 2*C*x*y + E*(x+y)

theorem contact_signed {κ : ℝ → ℝ} (s : ∀ t, κ (-t) = κ t) (x y u v : ℝ)
    (a : x*u ≤ 0) (b : y*v ≤ 0) :
    u*v*(κ (x-y)-κ (x+y)) = |u| * |v| * (κ (|x|-|y|)-κ (|x|+|y|)) := by
  rcases lt_trichotomy x 0 with l|rfl|l
  · have U : 0 ≤ u := le_of_not_gt fun h ↦ a.not_gt (mul_pos_of_neg_of_neg l h)
    rw [abs_of_neg l,abs_of_nonneg U]
    rcases lt_trichotomy y 0 with r|rfl|r
    · have V : 0 ≤ v := le_of_not_gt fun h ↦ b.not_gt (mul_pos_of_neg_of_neg r h)
      rw [abs_of_neg r,abs_of_nonneg V,show -x- -y = -(x-y) by ring,
        show -x+ -y = -(x+y) by ring,s,s]
    · simp
    · have V : v ≤ 0 := le_of_not_gt fun h ↦ b.not_gt (mul_pos r h)
      rw [abs_of_pos r,abs_of_nonpos V,show -x-y = -(x+y) by ring,
        show -x+y = -(x-y) by ring,s,s]
      ring
  · simp [s]
  have U : u ≤ 0 := le_of_not_gt fun h ↦ a.not_gt (mul_pos l h)
  rw [abs_of_pos l,abs_of_nonpos U]
  rcases lt_trichotomy y 0 with r|rfl|r
  · have V : 0 ≤ v := le_of_not_gt fun h ↦ b.not_gt (mul_pos_of_neg_of_neg r h)
    rw [abs_of_neg r,abs_of_nonneg V,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  · simp
  have V : v ≤ 0 := le_of_not_gt fun h ↦ b.not_gt (mul_pos r h)
  rw [abs_of_pos r,abs_of_nonpos V,neg_mul_neg]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

def mag (u : Front) (x : ℝ) := |(impulse u).val x|
def arm (u : Front) (x : ℝ) := |x| * mag u x

theorem point {κ : ℝ → ℝ} (s : ∀ t, κ (-t) = κ t) {C E : ℝ} (b : Contact κ C E)
    (x y : ℝ) :
    (impulse u).val x * (impulse u).val y * (κ (x-y)-κ (x+y)) ≤
      2*C*(arm u x*arm u y) + E*(arm u x*mag u y + mag u x*arm u y) := by
  unfold arm mag
  rcases lt_or_ge |x| 0.05 with l|l
  · rcases lt_or_ge |y| 0.05 with r|r
    · rw [contact_signed s _ _ _ _ (face d x) (face d y)]
      apply (mul_le_mul_of_nonneg_left (b _ ⟨abs_nonneg x,l.le⟩ _ ⟨abs_nonneg y,r.le⟩)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
      ring
    simp [off d r]
  simp [off d l]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.contact_signed
#check @Law.point
#print axioms Law.contact_signed
#print axioms Law.point
