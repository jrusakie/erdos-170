module

public import Ruler170.LowGeometry
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Dos cotas de derivación con una aproximación común y una pendiente.
El reparto de los cuatro errores usa una desigualdad cuadrática ponderada. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Forms.Array2

theorem hs_combine {U V W : Array2} {t p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : U.hs ≤ p^2) (hv : t^2 * V.hs ≤ q^2)
    (e : ∀ᵐ z ∂plane.restrict box, W.val z.1 z.2 = U.val z.1 z.2 + t*V.val z.1 z.2) :
    W.hs ≤ (p+q)^2 := by
  let μ := plane.restrict box
  have int (A : Array2) : Integrable (fun z : ℝ × ℝ ↦ A.val z.1 z.2 ^ 2) μ := A.hs_int
  have s : p*q*W.hs ≤ ((p+q)*q)*U.hs + ((p+q)*p*t^2)*V.hs := by
    unfold hs
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((int U).const_mul _) ((int V).const_mul _)]
    apply integral_mono_ae ((int W).const_mul _)
      (((int U).const_mul _).add ((int V).const_mul _))
    filter_upwards [e] with z hz
    rw [hz, Pi.add_apply]
    linarith only [sq_nonneg (q*U.val z.1 z.2 - p*t*V.val z.1 z.2)]
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  have a := mul_le_mul_of_nonneg_left hu (mul_pos (add_pos hp hq) hq).le
  have b := mul_le_mul_of_nonneg_left hv (mul_pos (add_pos hp hq) hp).le
  linarith only [a,b,s]

end Ruler170.Forms.Array2

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Stationary Ruler170.Borel

theorem fits_of_total {K : Kernel} {q : Jet K} {d : ℝ} (h : 0 ≤ d)
    (a : q.regular.hs ≤ d^2) (w : d+q.height ≤ 11.3809) : q.Fits 0.00243 := by
  refine ⟨d,h,a,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  have e := mul_le_mul_of_nonneg_left w dx_pos.le
  apply e.trans
  calc
    dx*11.3809 ≤ 0.00243 * 3.141592 := by norm_num [dx,b₀]
    _ ≤ 0.00243 * π := mul_le_mul_of_nonneg_left pi_gt_d6.le (by norm_num)

namespace Plan
variable {A : Plan}

structure JetData (A : Plan) where
  top : Jet (A.kernel 0.6219 0.0071)
  bottom : Jet (A.kernel 0.6219 (-0.0048))
  proxy : Array2
  diff : Array2
  anti : Array2
  slope : Array2
  approximated : ∀ᵐ z ∂plane.restrict box, top.regular.val z.1 z.2 =
    proxy.val z.1 z.2 + diff.val z.1 z.2 + anti.val z.1 z.2
  affine : ∀ᵐ z ∂plane.restrict box, bottom.regular.val z.1 z.2 =
    top.regular.val z.1 z.2 + (-0.0119)*slope.val z.1 z.2

structure JetData.Bounds (J : JetData A) : Prop where
  proxy : J.proxy.hs ≤ 21.256
  diff : J.diff.hs ≤ 0.00004
  anti : J.anti.hs ≤ 0.00003
  slope : J.slope.hs ≤ 8100
  top : J.top.height ≤ 6.7585
  bottom : J.bottom.height ≤ 5.6875

namespace JetData
variable {J : JetData A} (h : J.Bounds)
include h

theorem upper : J.top.regular.hs ≤ 4.6224^2 := by
  have s : (J.proxy.add J.diff).hs ≤ (4.6105+0.0064)^2 := by
    apply Array2.hs_combine (U := J.proxy) (V := J.diff) (t := 1)
      (by norm_num) (by norm_num) (h.proxy.trans (by norm_num))
      (by linarith only [h.diff])
    exact Filter.Eventually.of_forall (fun z ↦ by simp only [Array2.add,one_mul])
  rw [show (4.6224:ℝ) = 4.6105+0.0064+0.0055 by norm_num]
  apply Array2.hs_combine (V := J.anti) (t := 1) (by norm_num) (by norm_num) s
    (by linarith only [h.anti])
  simpa only [Array2.add,one_mul] using J.approximated

theorem lower : J.bottom.regular.hs ≤ 5.6934^2 := by
  rw [show (5.6934:ℝ) = 4.6224+1.071 by norm_num]
  apply Array2.hs_combine (V := J.slope) (t := -0.0119) (by norm_num) (by norm_num)
    (upper h) _ J.affine
  linarith only [h.slope]

theorem lines : ∀ r ∈ Second, ∃ d : Jet (A.kernel 0.6219 r), d.Fits 0.00243 := by
  intro r hr
  rcases (show r = -0.0048 ∨ r = 0.0071 from hr) with rfl|rfl
  · exact ⟨J.bottom,fits_of_total (by norm_num) (lower h) (by linarith only [h.bottom])⟩
  exact ⟨J.top,fits_of_total (by norm_num) (upper h) (by linarith only [h.top])⟩

theorem geometry (dirs : Forms.small A.axes)
    (signs : ∀ r ∈ Second, Sign (A.sign 0.6219 r)) : A.LowGeometry :=
  ⟨dirs,lines h,signs⟩

end JetData
end Plan
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace
#check @Plan.JetData.mk
#check @Plan.JetData.Bounds.mk
#check @Plan.JetData.lines
#check @Plan.JetData.geometry
#print axioms Ruler170.Forms.Array2.hs_combine
#print axioms fits_of_total
#print axioms Plan.JetData.lines
#print axioms Plan.JetData.geometry
