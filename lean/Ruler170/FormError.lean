module

public import Ruler170.FormHilbert

/-!
# Error of a replacement on a test vector

The comparison uses the Hilbert--Schmidt error of the two kernels
on the mesh, before any projection or sign test.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Array2
variable (U : Array2) {f : ℝ → ℝ} {e : ℝ}

theorem hs_bound (a : Frame f) : U.value f ^ 2 ≤ Spectral.weight f ^ 2 * U.hs := by
  let g : ℝ × ℝ → ℝ := fun z ↦ f z.1 * f z.2
  have E : Integrable (fun z ↦ g z ^ 2) plane := by
    simp only [g,mul_pow]
    exact a.signal.regular.second.mul_prod a.signal.regular.second
  have e : (∫ z, g z ^ 2 ∂plane) = Spectral.weight f ^ 2 := by
    simp only [g,mul_pow,plane,Spectral.weight]
    rw [integral_prod_mul (fun x ↦ f x ^ 2) (fun x ↦ f x ^ 2),sq]
  have C : Integrable (fun z ↦ g z * U.masked z) plane := by
    unfold g
    rw [U.on_mesh a]
    exact U.integrable a.signal a.signal
  have H := schwarz_integral E U.masked_int C
  rw [e,U.masked_sq] at H
  unfold g at H
  rw [U.on_mesh a] at H
  exact H

theorem error (a : Frame f) (p : 0 ≤ e) (b : U.hs ≤ e^2) :
    |U.value f| ≤ e * Spectral.weight f := by
  apply le_of_sq_le_sq _ (mul_nonneg p (nonnegative f))
  rw [sq_abs,mul_pow,mul_comm (e^2)]
  exact (U.hs_bound a).trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))

end Array2

def distance (K L : Kernel) :=
  ((Array2.kernel K).add ((Array2.kernel L).scale (-1))).hs

theorem perturb {K L : Kernel} {e : ℝ} {f : ℝ → ℝ} (a : Frame f) (p : 0 ≤ e)
    (b : distance K L ≤ e^2) :
    |K.operator.form f - L.operator.form f| ≤ e * Spectral.weight f := by
  unfold distance at b
  have E := Array2.error _ a p b
  rw [Array2.add_value _ _ a.signal,Array2.scale_value,neg_one_mul,← sub_eq_add_neg] at E
  have C (U : Kernel) : U.operator.form f = (Array2.kernel U).value f :=
    U.formula a a.signal
  rw [C K,C L]
  exact E

end Ruler170.Forms
#print axioms Ruler170.Forms.perturb
