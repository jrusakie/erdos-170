module

public import Ruler170.TinyTail

/-! Tres integrales de cola antes de acotar la masa y el precio. -/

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

variable {L : ℝ}

theorem cmp_tail (h : 0 < L) {g : ℝ → ℝ} (I : Integrable g) {n : ℕ} (a : 0 < n)
    (u : ∀ x, L < x → g x ≤ 6.4/x^(n+1)) :
    (∫ x in Ioi L, g x) ≤ 6.4 / (n*L^n) := by
  obtain ⟨A,B⟩ := power_tail h a
  refine (setIntegral_mono_on I.integrableOn (A.const_mul 6.4) measurableSet_Ioi
    (fun x hx ↦ by simpa only [div_eq_mul_inv] using u x hx)).trans ?_
  rw [integral_const_mul,B]
  exact le_of_eq (by ring)

variable (h : 150 ≤ L)
include h

theorem mass_tail : (∫ x in Ioi L, |f x|) ≤ 2.14/L^3 := by
  have P : 0 < L := by linarith
  refine (cmp_tail P f_int.abs (by decide : 0 < 3) ?_).trans ?_
  · intro x hx
    obtain ⟨a,b⟩ := f_tail (h.trans hx.le)
    rwa [abs_of_nonneg a]
  norm_num
  field_simp
  norm_num

theorem first_tail : (∫ x in Ioi L, |f x| * |x|) ≤ 3.2/L^2 := by
  have P : 0 < L := by linarith
  refine (cmp_tail P first_int (by decide : 0 < 2) ?_).trans_eq ?_
  · intro x hx
    have X := P.trans hx
    obtain ⟨a,b⟩ := f_tail (h.trans hx.le)
    rw [abs_of_nonneg a,abs_of_pos X]
    exact (mul_le_mul_of_nonneg_right b X.le).trans_eq (by field_simp)
  push_cast
  ring

theorem second_tail : (∫ x in Ioi L, |f x| * x^2) ≤ 6.4/L := by
  have P : 0 < L := by linarith
  refine (cmp_tail P second_int (by decide : 0 < 1) ?_).trans_eq ?_
  · intro x hx
    have X := P.trans hx
    obtain ⟨a,b⟩ := f_tail (h.trans hx.le)
    rw [abs_of_nonneg a]
    exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans_eq (by field_simp)
  norm_num

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.mass_tail
#check @Ruler170.FinitePoly.Tiny.first_tail
#check @Ruler170.FinitePoly.Tiny.second_tail
#print axioms Ruler170.FinitePoly.Tiny.mass_tail
#print axioms Ruler170.FinitePoly.Tiny.first_tail
#print axioms Ruler170.FinitePoly.Tiny.second_tail
