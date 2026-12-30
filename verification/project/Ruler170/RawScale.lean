module

public import Ruler170.RawExponent

/-! Recintos de la raíz del peso y de su inversa antes de las comparaciones de perfil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def center (b : ℝ) := √0.055 * exp (1.12-2*b)

theorem center_range {b : ℝ} (p : b ≤ b₀) (h : b₀-b ≤ 1e-30) :
    center b ∈ Icc (0.52172982:ℝ) 0.52172986 := by
  have B : 1.12-2*b ∈ Icc (0.7996056789:ℝ) 0.7996056791 := by
    norm_num [b₀] at p h
    constructor <;> linarith only [p,h]
  have R : √0.055 ∈ Icc (0.2345207879:ℝ) 0.2345207881 := by
    constructor
    · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (Real.sqrt_le_iff).mpr (by norm_num)
  have L := (Wide.approx_exp (by norm_num : (0:ℝ) ≤ 0.7996056789) (by norm_num)).1.trans
    (exp_le_exp.mpr B.1)
  have U := (exp_le_exp.mpr B.2).trans
    (Wide.approx_exp (by norm_num) (by norm_num : (0.7996056791:ℝ) ≤ 1)).2
  exact ⟨le_trans (by norm_num [Wide.approx]) (mul_le_mul R.1 L
    (by norm_num [Wide.approx]) (sqrt_nonneg _)),
    (mul_le_mul R.2 U (exp_pos _).le (by norm_num)).trans (by norm_num [Wide.approx])⟩

structure RootFit (b x : ℝ) : Prop where
  lower : 0.19 ≤ √(Borel.weight b x)
  upper : √(Borel.weight b x) ≤ 2
  rise : |√(Borel.weight b x) - expPoly risePoly x| ≤ 0.0000005
  fall : |(√(Borel.weight b x))⁻¹ - expPoly fallPoly x| ≤ 0.0000005

theorem root_fit {b x : ℝ} (p : b ≤ b₀) (h : b₀-b ≤ 1e-30) (hx : x ∈ Icc (0.1:ℝ) 1.06) :
    RootFit b x := by
  have C := center_range p h
  have c : 0 < center b := lt_of_lt_of_le (by norm_num) C.1
  have R : √(Borel.weight b x) = center b * exp (2*x-1.12) := by
    rw [Ruler170.Wirtinger.Trace.weighted,center,mul_assoc,← exp_add]
    congr 2
    ring
  have T : |2*x-1.12| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have U : |1.12-2*x| ≤ 1 := (abs_sub_comm ..).trans_le T
  have V : |(center b)⁻¹ - 1.916700787| ≤ 0.0000001 := by
    rw [← one_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ c,div_le_iff₀ c]
    constructor <;> linarith only [C.1,C.2]
  constructor
  · have H := mul_le_mul_of_nonneg_left (exp_small U).2 (sqrt_nonneg (Borel.weight b x))
    rw [R,mul_assoc,← exp_add,show 2*x-1.12+(1.12-2*x)=0 by ring,exp_zero] at H
    rw [R]
    linarith only [H,C.1]
  · rw [R]
    exact (mul_le_mul C.2 (exp_small T).2 (exp_pos _).le (by norm_num)).trans (by norm_num)
  · rw [R,rise_eq]
    exact exp_product (abs_le.mpr ⟨by linarith only [C.1],by linarith only [C.2]⟩) (by norm_num) T
  rw [R,mul_inv,← exp_neg,neg_sub,fall_eq]
  exact exp_product V (by norm_num) U

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.center_range
#check @RawPrice.root_fit
#print axioms RawPrice.center_range
#print axioms RawPrice.root_fit
