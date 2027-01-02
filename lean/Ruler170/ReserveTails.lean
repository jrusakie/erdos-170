module

public import Ruler170.ReservePrecision

/-! Integrales de ambos lados del extremo derecho con el nudo móvil. -/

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


open Stationary.Solution Gap
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

include S

theorem right_point {x : ℝ} (hx : x ∈ Icc (1:ℝ) 1.16) :
    |a*S.extension.val x + approx false forward dual x - 1| ≤ 2e-30 := by
  have B := axis_bounds S.1.start
  have r : x ∈ Icc (1:ℝ) (1+b) := ⟨hx.1,by linarith only [B.1,hx.2]⟩
  have d : x ∈ Icc b 1.2 := ⟨by linarith only [B.2,hx.1],by linarith only [hx.2]⟩
  have c := S.extension_recurrence _ d
  have v := convolve_inner S.1.piece S.extension w (fun _ q ↦ S.extension_on q.1 q.2) r
  let H : Test := ⟨h,S.1.measurable,S.1.bdd⟩
  rw [AtZero.low_eval (f := H) S.1.integrable] at v
  change (∫ y, h y * S.extension.val (x-y)) = _ at v
  rw [v] at c
  rw [abs_le]
  have C := conv_precise S (ht := hx.2.trans (by norm_num : (1.16:ℝ) ≤ 2))
  constructor <;> linarith only [c,abs_le.mp C]

theorem right_primitive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |a*(∫ x in (1:ℝ)..1+t, S.extension.val x) + (topRight t - topRight 0)| ≤ 1e-29 := by
  have L := le_add_of_nonneg_right (a := (1:ℝ)) ht.1
  have C : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioc 1 (1+t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have I : IntegrableOn S.extension.val (Ioc 1 (1+t)) := (Borel.good _).integrable _
  have E : |∫ x in Ioc 1 (1+t),
      a*S.extension.val x + approx false forward dual x - 1| ≤ 1e-29 := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (C := 2e-30) (fun x hx ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact right_point S ⟨hx.1.le,by linarith only [hx.2,ht.2]⟩
    rw [Real.volume_real_Ioc_of_le L]
    linarith only [ht.2]
  have A := I.integrable.const_mul a
  have D := portion_int forward dual t
  have AD : IntegrableOn (fun x ↦ a*S.extension.val x + approx false forward dual x)
      (Ioc 1 (1+t)) := A.add D
  rw [integral_sub AD.integrable C.integrable,integral_add A D.integrable,integral_const_mul,
    portion _ _ ht.1,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le L] at E
  rw [intervalIntegral.integral_of_le L,topRight,topRight,add_zero]
  convert E using 2
  ring

theorem left_primitive {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |(∫ x in (1-t)..1, S.extension.val x) - (topLeft t - topLeft 0)| ≤ 1e-29 := by
  have E := intervalIntegral.integral_comp_sub_left S.extension.val (a := 0) (b := t) 1
  rw [sub_zero] at E
  have I : IntegrableOn (fun x ↦ S.extension.val (1-x)) (Ioc 0 t) :=
    ((Borel.good _).comp (measurable_const.sub measurable_id)).integrable _
  rw [← E,intervalIntegral.integral_of_le ht.1,topLeft,topLeft,
    ← primitive_diff _ _ ht.1,← integral_sub I.integrable (primitive_int _ _ _ _),
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae' measure_Ioc_lt_top (C := 1e-30) ?_).trans ?_
  · filter_upwards [(Jets.near Jets.v_good true).close] with x p
    intro hx
    have B := axis_bounds S.1.start
    have l : 0 ≤ 1-x := by linarith only [hx.2,ht.2]
    have r : 1-x ≤ 1 := by linarith only [hx.1]
    have c := S.w_close (1-x) ⟨by linarith only [B.2,hx.2,ht.2],r⟩
    rw [max_eq_right (by unfold b₀; linarith only [hx.2,ht.2] : b₀ ≤ 1-x)] at c
    have f : |Jets.evalT (Jets.source dual true false) Jets.S x - dual.val (1-x)| ≤
        1e-70 := p (by linarith only [hx.2,ht.2])
    rw [Real.norm_eq_abs,S.extension_on l r,abs_le]
    constructor <;> linarith only [abs_le.mp c,abs_le.mp f]
  rw [Real.volume_real_Ioc_of_le ht.1]
  linarith only [ht.2]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.right_point
#check @Reserve.right_primitive
#check @Reserve.left_primitive
#print axioms Reserve.right_point
#print axioms Reserve.right_primitive
#print axioms Reserve.left_primitive
