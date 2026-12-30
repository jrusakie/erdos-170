module

public import Ruler170.TinyFloor

/-! Una misma factura para el suelo y el techo de la inclinación. -/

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

variable {L z x : ℝ}

theorem paid_cont (L z : ℝ) (b : Bool) :
    Continuous (fun x ↦ mix L z x * paySide b (avg (tilt L) z x)) :=
  (mix_cont _ _).mul ((side_cont b).comp (avg_cont _ _))

theorem inside_point (p : 0 < L) (u : 0 ≤ z) (v : z ≤ L)
    (b : Bool) (i : x ∈ Icc (z-L) L) :
    paySide b (chord L z) * (f x*f (z-x)) + 0.175*level L^2 ≤
      mix L z x * paySide b (avg (tilt L) z x) +
        middle L z * (0.025/L^2) * crossWeight z x := by
  have B : 0.175 ≤ paySide b (avg (tilt L) z x) := by
    unfold paySide
    split
    · linarith only [avg_inside p v i]
    linarith only [(tilted_range p u i).1]
  have C : |paySide b (chord L z)-paySide b (avg (tilt L) z x)| ≤
      middle L z * (0.025/L^2) * (|x| * |z-x|) := by
    rw [side_gap]
    exact avg_near p u i
  have K := mul_le_mul_of_nonneg_right C (abs_nonneg (f x*f (z-x)))
  rw [← abs_mul] at K
  have Z := (le_abs_self _).trans K
  rw [abs_mul (f x)] at Z
  simp only [mix,crossWeight,abs_mul]
  linarith only [Z,mul_le_mul_of_nonneg_right B (sq_nonneg (level L))]

theorem inside_bill (p : 0 < L) (u : 0 ≤ z) (v : z ≤ L) (b : Bool) :
    paySide b (chord L z) * core L z + 0.175*fund L z ≤ balance b L z +
      middle L z * (0.025/L^2) * (∫ x in Icc (z-L) L, crossWeight z x) := by
  let c := middle L z * (0.025/L^2)
  have A : IntegrableOn (fun x ↦ paySide b (chord L z) * (f x*f (z-x))) (Icc (z-L) L) :=
    (product_int z).integrableOn.const_mul _
  have B : IntegrableOn (fun _ ↦ 0.175*level L^2) (Icc (z-L) L) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have C : IntegrableOn (fun x ↦ mix L z x * paySide b (avg (tilt L) z x))
    (Icc (z-L) L) := (paid_cont _ _ _).integrableOn_Icc
  have D : IntegrableOn (fun x ↦ c * crossWeight z x) (Icc (z-L) L) :=
    (cross_cont _).integrableOn_Icc.const_mul _
  have E := setIntegral_mono_on (A.add B) (C.add D) measurableSet_Icc
    (fun x hx ↦ inside_point p u v b hx)
  simp only [Pi.add_apply,integral_add A B,integral_add C D,integral_const_mul,
    setIntegral_const,Real.volume_real_Icc_of_le (by linarith : z-L ≤ L),smul_eq_mul] at E
  unfold balance core fund
  unfold c at E
  linarith only [E]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.inside_point
#check @Ruler170.FinitePoly.Tiny.inside_bill
#print axioms Ruler170.FinitePoly.Tiny.inside_point
#print axioms Ruler170.FinitePoly.Tiny.inside_bill
