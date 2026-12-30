module

public import Ruler170.AffinePrices
public import Ruler170.InnerBand

/-!
# Correlation densities in the orientation of the stationary equations
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

variable {f g : Test} (hf : Integrable f.val) (hg : Integrable g.val)

theorem low_eval (q : Test) (x : ℝ) :
    (right (signed _ hf) q).val x = ∫ y, f.val y * q.val (x-y) := by
  change read (shift x (rev q)) _ = _
  rw [signed_read]
  apply integral_congr_ae
  filter_upwards with y
  change _ * q.val (-(y-x)) = _
  rw [neg_sub]

theorem reverse_eval (q : Test) (x : ℝ) :
    (right (flip (signed _ hf)) q).val x = Stationary.corr f.val q.val x := by
  change read (shift x (rev q)) _ = _
  rw [reverse_read,signed_read,Stationary.corr]
  apply integral_congr_ae
  filter_upwards with y
  change _ * q.val (-(-y-x)) = _
  rw [neg_sub,sub_neg_eq_add,add_comm x y]

theorem directed :
    (right (flip (signed _ hf)) g).val = Stationary.corr f.val g.val :=
  funext (reverse_eval hf g)

include hf hg in
theorem corr_int : Integrable (Stationary.corr f.val g.val) := by
  rw [← directed hf]
  exact Switch.int hg _

theorem corr_read (q : Test) :
    read q (corr (signed _ hf) (signed _ hg)) = ∫ x, Stationary.corr f.val g.val x * q.val x := by
  rw [← Switch.signed_eq hg,signed_read,directed]

variable {b : ℝ} {a c : ℝ → ℝ}

theorem past (hb : 0 < b) (A : Stationary.Piece b a) (C : Stationary.Piece b c)
    {t : ℝ} (h : 1 < t) : Stationary.corr a c t = 0 := by
  rw [Stationary.corr]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change a x * c (x+t) = 0
  by_cases e : x ∈ Icc b 1
  · rw [C.off (x+t) (fun u ↦ by linarith only [e.1,u.2,h,hb]),mul_zero]
  rw [A.off x e,zero_mul]

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.corr_read
