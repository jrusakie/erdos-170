module

public import Ruler170.TinyRimCost

/-! Pago del borde del corte recto por la densidad constante. -/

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

def rimBase (b : Bool) (L z : ℝ) :=
  if b then 1.3-middle L z * 1.01 else middle L z

variable {L z x : ℝ} (h : 358 ≤ L) (a : L-40 ≤ z) (d : z ≤ L+150)

include h a d

theorem rim_bounds (b : Bool) (i : x ∈ Icc (z-L) L) :
    0 ≤ rimBase b L z ∧ rimBase b L z ≤ paySide b (avg (tilt L) z x) ∧
    paySide b (avg (tilt L) z x) ≤ 1.2*rimBase b L z := by
  obtain ⟨A,B⟩ := bounds_rim h a d i
  have C := avg_ge L z x
  have D := middle_pos L z
  cases b <;> simp only [rimBase,paySide,Bool.false_eq_true,ite_false,ite_true] <;>
    (refine ⟨?_,?_,?_⟩) <;> linarith only [A,B,C,D]

theorem rim_point (b : Bool) (i : x ∈ Icc (z-L) L) :
    rimBase b L z * 0.0125 ≤
      L^4*(mix L z x * paySide b (avg (tilt L) z x)) +
      (1.2*rimBase b L z)*(debit x+debit (z-x)) := by
  obtain ⟨B,C,D⟩ := rim_bounds h a d b i
  have V := pair_cost h (show L-40 ≤ x+(z-x) by linarith only [a])
  have K := mul_le_mul_of_nonneg_right V (B.trans C)
  have J := mul_le_mul_of_nonneg_right D (add_nonneg (debit_pos x) (debit_pos (z-x)))
  have P := congrArg (fun y ↦ y * paySide b (avg (tilt L) z x)) (level_sq (by linarith : 0 < L))
  rw [mix]
  linarith only [P,C,J,K]

theorem rim_sign (b : Bool) : 0 ≤ balance b L z := by
  have V : z ≤ 2*L := by linarith
  have T : z-L ≤ L := by linarith
  have B := (rim_bounds h a d b (show L ∈ Icc (z-L) L from ⟨T,le_rfl⟩)).1
  let c := rimBase b L z
  let G := fun x ↦ mix L z x * paySide b (avg (tilt L) z x)
  have I : IntegrableOn (fun x ↦ L^4 * G x) (Icc (z-L) L) :=
    (paid_cont L z b).integrableOn_Icc.const_mul _
  have J : IntegrableOn (fun x ↦ debit (z-x)) (Icc (z-L) L) :=
    (debit_int.comp_sub_left z).integrableOn
  have K : IntegrableOn (fun x ↦ (1.2*c)*(debit x + debit (z-x))) (Icc (z-L) L) :=
    (debit_int.integrableOn.add J).const_mul _
  have S := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
    (I.add K) measurableSet_Icc (fun x hx ↦ rim_point h a d b hx)
  change (∫ _ in Icc (z-L) L, c*0.0125) ≤ ∫ x in Icc (z-L) L,
    L^4*G x + (1.2*c)*(debit x+debit (z-x)) at S
  rw [setIntegral_const,Real.volume_real_Icc_of_le T,smul_eq_mul,integral_add I K,
    integral_const_mul,integral_const_mul,integral_add debit_int.integrableOn J,flip_area V] at S
  have E := (integral_mono_measure (Measure.restrict_le_self (s:=Icc (z-L) L))
    (ae_of_all _ debit_pos) debit_int).trans debit_area
  have P : 0 < L := by linarith
  apply nonneg_of_mul_nonneg_right _ (pow_pos P 4)
  change 0 ≤ L^4 * ∫ x in Icc (z-L) L, G x
  have C : 0 ≤ c := B
  linarith only [S,mul_le_mul_of_nonneg_left E C,
    mul_le_mul_of_nonneg_left (show 208 ≤ 2*L-z by linarith) C,C]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.rim_bounds
#check @Ruler170.FinitePoly.Tiny.rim_sign
#print axioms Ruler170.FinitePoly.Tiny.rim_bounds
#print axioms Ruler170.FinitePoly.Tiny.rim_sign
