module

public import Ruler170.CylinderLast

/-!
# A one-cell correction for arbitrary repeated labels

The denominator in the correction uses the actual number of labels
in the terminal cell, which can greatly exceed the square root of w.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

open Real SparseRulers.Reference
variable {ι : Type*} [Fintype ι] {h w : ℕ} {site : ι → ℕ} (H : Counts h w site)
include H

theorem terminal (hw : 0 < w) (hc : 0 < (fiber site h).card) :
    rulerConstant ≤ (Fintype.card ι / √w + √w / (fiber site h).card) / √((h:ℝ)+1) := by
  obtain ⟨μ,i,G,Q,u,U,L⟩ := grid (by omega : 0 < h+1) (by omega : h < h+1) hw site
    (fun x ↦ Nat.lt_succ_iff.mpr (H.1 x)) (signed H)
  let a : ℝ≥0 := ⟨√w / (fiber site h).card / √((h:ℝ)+1),by positivity⟩
  have E : 1 ≤ (a:ℝ) * u * (fiber site h).card := by
    change 1 ≤ √w / (fiber site h).card / √((h:ℝ)+1) * _ * _
    rw [U,mul_one_div,Real.sqrt_div (by positivity)]
    push_cast
    apply le_of_eq
    field_simp
  have F : endStrip (h/((h+1:ℕ):ℝ)) ≤ a • μ := by
    rw [L]
    convert scaled site h E using 2
    push_cast
    rfl
  refine (upper G a F).trans ((add_le_add_left Q (a:ℝ)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity)]
  change _ + √w / (fiber site h).card / √((h:ℝ)+1) = _
  push_cast
  ring

theorem bound (hw : 0 < w) :
    rulerConstant ≤ (Fintype.card ι / √w + 1) / √((h:ℝ)+1) := by
  obtain ⟨f,K,l⟩ := oriented H
  have j : 0 < (fiber f h).card := by
    by_contra! e
    have H₀ := Nat.eq_zero_of_le_zero e
    rw [H₀] at l
    norm_num at l
    omega
  have P : √(w:ℝ) ≤ (fiber f h).card :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast l⟩
  exact (terminal K hw j).trans (div_le_div_of_nonneg_right
    (add_le_add_right ((div_le_one (by positivity)).mpr P) _) (by positivity))

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.bound
