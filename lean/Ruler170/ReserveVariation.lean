module

public import Ruler170.ReserveBoundary

/-! Coste en L¹ de una correlación y de sus dos orientaciones en un semieje. -/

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



variable {f g : ℝ → ℝ} {a b z : ℝ}

theorem size_corr (F : Stationary.Piece a f) (G : Stationary.Piece b g) :
    Integrable (Stationary.corr f g) ∧ size (Stationary.corr f g) ≤ size f * size g := by
  let U : Test := ⟨f,F.meas,F.bdd⟩
  let V : Test := ⟨g,G.meas,G.bdd⟩
  let X : Test := ⟨fun x ↦ |f x|,F.absolute.meas,F.absolute.bdd⟩
  let Y : Test := ⟨fun x ↦ |g x|,G.absolute.meas,G.absolute.bdd⟩
  have I : Integrable (Stationary.corr f g) :=
    AtZero.corr_int (f := U) (g := V) F.integrable G.integrable
  have J := AtZero.corr_int (f := X) (g := Y) F.absolute.integrable G.absolute.integrable
  have E := AtZero.corr_read (f := X) (g := Y) F.absolute.integrable G.absolute.integrable (fixed 1)
  have L (x : ℝ) :
      (Borel.slice (signed Y.val G.absolute.integrable) (fixed 1)).val x = size g := by
    change read (shift x (fixed 1)) _ = _
    rw [signed_read]
    change (∫ y, |g y| * 1) = _
    simp only [mul_one,Stationary.size]
  rw [← read_left,signed_read] at E
  simp only [L,integral_mul_const,fixed_val,mul_one] at E
  refine ⟨I,(integral_mono I.abs J fun t ↦ ?_).trans_eq E.symm⟩
  change |∫ x, f x * g (x+t)| ≤ ∫ x, |f x| * |g (x+t)|
  simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm
    (fun x ↦ f x * g (x+t))

def rightDiff (b z : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if b ≤ x then |f x| + |f (-x-z)| else 0

theorem two_sides (F : Integrable f) (p : 0 < b) (h : 0 ≤ z) :
    Integrable (rightDiff b z f) ∧ (∫ x, rightDiff b z f x) ≤ size f := by
  have I : Integrable (rightDiff b z f) := by
    change Integrable ((Ici b).indicator (fun x ↦ |f x| + |f (-x-z)|))
    exact (F.abs.add ((F.comp_sub_right z).comp_neg.abs)).indicator measurableSet_Ici
  have E : (∫ x, rightDiff b z f (-x-z)) = ∫ x, rightDiff b z f x := by
    rw [integral_neg_eq_self (fun x ↦ rightDiff b z f (x-z)),integral_sub_right_eq_self]
  have C : (∫ x, rightDiff b z f x + rightDiff b z f (-x-z)) ≤
      ∫ x, |f x| + |f (-x-z)| := by
    apply integral_mono (I.add ((I.comp_sub_right z).comp_neg))
      (F.abs.add ((F.comp_sub_right z).comp_neg.abs))
    intro x
    simp only [Pi.add_apply, rightDiff]
    rw [show -(-x-z)-z = x by ring]
    split_ifs <;> linarith [abs_nonneg (f x),abs_nonneg (f (-x-z))]
  rw [integral_add I ((I.comp_sub_right z).comp_neg),E,
    integral_add F.abs ((F.comp_sub_right z).comp_neg.abs),
    integral_neg_eq_self (fun x ↦ |f (x-z)|),integral_sub_right_eq_self (fun x ↦ |f x|)] at C
  exact ⟨I,by unfold Stationary.size; linarith only [C]⟩

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.size_corr
#check @Reserve.two_sides
#print axioms Reserve.size_corr
#print axioms Reserve.two_sides
