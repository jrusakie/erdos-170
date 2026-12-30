module

public import Ruler170.TinyAbsolute

/-! Cola de una semirrecta con el sexto momento cuadrático. -/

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

theorem power_tail {R : ℝ} (h : 0 < R) {n : ℕ} (a : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ (x^(n+1))⁻¹) (Ioi R) ∧
    (∫ x in Ioi R, (x^(n+1))⁻¹) = 1/(n*R^n) := by
  have P : 0 < (n:ℝ) := by exact_mod_cast a
  have k : -((↑(n+1:ℕ)):ℝ) < -1 := by push_cast;linarith
  have A := integrableOn_Ioi_rpow_of_lt k h
  have B := integral_Ioi_rpow_of_lt k h
  simp only [show (-((↑(n+1:ℕ)):ℝ))+1 = -(n:ℝ) by push_cast;ring,
    Real.rpow_neg_natCast,zpow_neg,zpow_natCast] at A B
  exact ⟨A,B.trans (by field_simp)⟩

theorem six_cap : (∫ x, (x^3*f x)^2) ≤ 625 :=
  six_energy.bill (by norm_num) (by norm_num)

theorem tail_40 : (∫ x in Ioi (40:ℝ), |f x|) ≤ 0.00111 := by
  obtain ⟨I,R⟩ := power_tail (by norm_num : (0:ℝ) < 40) (by decide : 0 < 5)
  let A := fun x : ℝ ↦ x^3*|f x|
  let B := fun x : ℝ ↦ (x^3)⁻¹
  have a : (fun x ↦ A x ^ 2) = fun x ↦ (x^3*f x)^2 := by
    funext x; simp only [A,mul_pow,sq_abs]
  have b : (fun x ↦ B x ^ 2) = fun x ↦ (x^(5+1))⁻¹ := by
    funext x; simp only [B,inv_pow,← pow_mul]
  have E (x : ℝ) (hx : x ∈ Ioi (40:ℝ)) : A x * B x = |f x| := by
    have X : 0 < x := lt_trans (by norm_num) (mem_Ioi.mp hx)
    unfold A B
    field_simp
  have Ai : IntegrableOn (fun x ↦ A x^2) (Ioi (40:ℝ)) := a.symm ▸ six_energy.1.integrableOn
  have Bi : IntegrableOn (fun x ↦ B x^2) (Ioi (40:ℝ)) := b.symm ▸ I
  have Ei : IntegrableOn (fun x ↦ A x * B x) (Ioi (40:ℝ)) :=
    f_int.abs.integrableOn.congr_fun (fun x hx ↦ (E x hx).symm) measurableSet_Ioi
  have S := Forms.schwarz_integral (f:=A) (g:=B) Ai Bi Ei
  rw [setIntegral_congr_fun measurableSet_Ioi E,a,b,R] at S
  apply le_of_sq_le_sq _ (by norm_num)
  refine S.trans ((mul_le_mul_of_nonneg_right
    ((integral_mono_measure (Measure.restrict_le_self (s:=Ioi (40:ℝ))) (ae_of_all _ fun x ↦ sq_nonneg _) six_energy.1).trans six_cap)
    (by positivity)).trans ?_)
  norm_num

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.power_tail
#check @Ruler170.FinitePoly.Tiny.tail_40
#print axioms Ruler170.FinitePoly.Tiny.power_tail
#print axioms Ruler170.FinitePoly.Tiny.tail_40
