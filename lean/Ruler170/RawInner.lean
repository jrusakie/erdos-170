module

public import Ruler170.RawOuter

/-! El salto del perfil interior en el nudo móvil se paga sólo en la franja intermedia. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Stationary.Solution

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)
variable {n : ℤ} {s : Shape} {x : ℝ}

include S P in
theorem inner_diff (v : |Gap.Curve.coeff n| ≤ 0.01) (hx : x ∈ Icc (0:ℝ) 1) :
    let u := basisOf S P (Gap.Curve.coeff n)
    |u.shape.val 1 - u.shape.val x - u.shape.val 1*Law.afterOne.val x -
      Law.actual (rightU n) x| ≤ 1e-9 + 0.06 * strip b x := by
  dsimp only
  have B := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have H := v.trans (by norm_num : (0.01:ℝ) ≤ 1)
  have D := Law.right_front S P H hx
  have J := Law.shape_knot S P H
  have T := Gap.tip_error S H
  rw [Law.flatRight,add_val,sub_val,scale_val,scale_val,Law.afterOne_eq,
    ite_eq_right hx.2.not_gt,mul_zero,add_zero,Law.jump_value] at D
  change |(basisOf S P _).shape.val x - (basisOf S P _).shape.val b *
    (if b ≤ x then 1 else 0) - _| ≤ _ at D
  rw [Law.afterOne_eq,ite_eq_right hx.2.not_gt,mul_zero,sub_zero,
    Gap.shape_last S P _ (x := 1) ⟨by linarith only [S.1.start_pos],le_rfl⟩,
    rightU_eq n hx.1,Law.frontI_eq,abs_le,strip]
  rcases le_or_gt b₀ x with t|t
  · rw [ite_eq_left (B.trans t),mul_one] at D
    rw [ite_eq_left t,indicator_of_notMem (show x ∉ Ico b b₀ from fun p ↦ t.not_gt p.2)]
    constructor <;> linarith only [abs_le.mp T,abs_le.mp J,abs_le.mp D]
  rw [ite_eq_right t.not_ge]
  rcases le_or_gt b x with l|l
  · rw [ite_eq_left l,mul_one] at D
    rw [indicator_of_mem (show x ∈ Ico b b₀ from ⟨l,t⟩)]
    unfold Law.slope0 at J
    constructor <;> linarith only [abs_le.mp T,abs_le.mp J,abs_le.mp D,abs_le.mp v]
  rw [ite_eq_right l.not_ge,mul_zero] at D
  rw [indicator_of_notMem (show x ∉ Ico b b₀ from fun p ↦ l.not_ge p.1)]
  constructor <;> linarith only [abs_le.mp T,abs_le.mp D]

include S P in
theorem Inner.estimate (v : |Gap.Curve.coeff n| ≤ 0.01) (e : Inner n s)
    (hx : x ∈ Icc (0.1:ℝ) 1.216) :
    |χ (basisOf S P (Gap.Curve.coeff n)) x - s.val x| ≤ 0.00017 + strip b x ∧ |s.val x| ≤ 2 := by
  rcases le_or_gt x 1 with X|X
  · have r : x ∈ Icc (0.1:ℝ) 1.06 := ⟨hx.1,by linarith only [X]⟩
    have B := (verified_residuals.narrow.toTables.arc.locate S).2.2
    have W := root_fit (sub_pos.mp B.1).le (B.2.1.le.trans (by norm_num)) r
    have H := (height e.one e.top r).trans (show _ ≤ (2:ℝ) by norm_num)
    refine ⟨W.second H ?_,H⟩
    have p : 0 ≤ x := le_trans (by norm_num) hx.1
    have D := error e.fall e.front (x := x) (by norm_num; exact ⟨by linarith only [hx.1],X⟩)
      ⟨p,by linarith only [X]⟩
    exact (abs_sub_le _ _ _).trans ((add_le_add (inner_diff S P v ⟨p,X⟩) D).trans
      (by push_cast; linarith))
  have p : b₀ ≤ 0.17 := by norm_num [b₀]
  rw [right_zero _ X,Shape.val,ite_eq_right (by linarith only [p,X]),
    ite_eq_right (by linarith only [p,X]),ite_eq_right (by linarith only [X,show 0 ≤ b₀ by norm_num [b₀]]),
    ite_eq_right X.le.not_gt,e.stop]
  norm_num [ev,Enclose.eval]
  linarith only [strip_nn b x]

theorem pair_of_tables {z : Shape} (v : |Gap.Curve.coeff n| ≤ 0.01) (f : Outer n s) (j : Inner n z) :
    Pair (basis (Gap.Curve.coeff n)) s.val z.val := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  have B := (E.arc.locate S).2.2
  rw [basis,basis_exists.choose_spec S P]
  exact ⟨(sub_pos.mp B.1).le,B.2.1.le.trans (by norm_num),fun _ h ↦ f.estimate S P v h,
    fun _ h ↦ j.estimate S P v h⟩

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.inner_diff
#check @RawPrice.Inner.estimate
#check @RawPrice.pair_of_tables
#print axioms RawPrice.inner_diff
#print axioms RawPrice.Inner.estimate
#print axioms RawPrice.pair_of_tables
