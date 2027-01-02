module

public import Ruler170.TinyDerivatives
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrabilidad absoluta por los segundos momentos cuadráticos consecutivos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

theorem squared_f : Integrable (fun x ↦ f x ^ 2) :=
  image_int (Q_cont 0) (by decide : 0 ≤ (1:ℕ))

theorem squared_xf : Integrable (fun x ↦ (x*f x)^2) := by
  simpa only [image_one,neg_mul,neg_sq] using
    image_int (Q_cont 1) (by decide : 1 ≤ (1:ℕ))

theorem squared_xxf : Integrable (fun x ↦ (x^2*f x)^2) := by
  simpa only [image_two,neg_sq] using
    image_int (Q_cont 2) (by decide : 0 ≤ (1:ℕ))

theorem squared_xxxf : Integrable (fun x ↦ (x^3*f x)^2) := by
  simpa only [image_three] using image_int (Q_cont 3) (by decide : 1 ≤ (1:ℕ))

theorem integrable_pair {g : ℝ → ℝ} (h : Continuous g)
    (s : Integrable (fun x ↦ (g x)^2)) (p : Integrable (fun x ↦ (x*g x)^2)) :
    Integrable g := by
  refine ((s.add p).add integrable_inv_one_add_sq).mono' h.aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  change ‖g x‖ ≤ (g x)^2+(x*g x)^2+(1+x^2)⁻¹
  rw [norm_eq_abs]
  have K : 0 < 1+x^2 := by positivity
  apply le_of_mul_le_mul_left _ K
  rw [mul_add,mul_inv_cancel₀ K.ne']
  have B := sq_nonneg ((1+x^2)*|g x|-1)
  rw [sub_sq,mul_pow,sq_abs] at B
  linarith only [B,sq_nonneg ((1+x^2)*g x)]

theorem f_int : Integrable f := integrable_pair f_cont squared_f squared_xf

theorem xf_int : Integrable (fun x ↦ x*f x) := by
  apply integrable_pair (continuous_id.mul f_cont) squared_xf
  simpa only [sq,mul_assoc,Pi.mul_apply,id_eq] using squared_xxf

theorem xxf_int : Integrable (fun x ↦ x^2*f x) := by
  apply integrable_pair ((continuous_id.pow 2).mul f_cont) squared_xxf
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,Pi.mul_apply,id_eq] using squared_xxxf

theorem f_reg : Regular f := ⟨f_int,squared_f⟩

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.integrable_pair
#check @Ruler170.FinitePoly.Tiny.f_int
#check @Ruler170.FinitePoly.Tiny.xf_int
#check @Ruler170.FinitePoly.Tiny.xxf_int
#print axioms Ruler170.FinitePoly.Tiny.integrable_pair
#print axioms Ruler170.FinitePoly.Tiny.f_int
#print axioms Ruler170.FinitePoly.Tiny.xf_int
#print axioms Ruler170.FinitePoly.Tiny.xxf_int
