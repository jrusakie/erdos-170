module

public import Ruler170.NearTails

/-! Apoyo del reflejo y precio de los saltos de la proyección. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def tag (a b : ℝ) := (Icc a b).indicator (fun _ ↦ (1:ℝ))
theorem tag_range (a b x : ℝ) : tag a b x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ Icc a b
  · simp [tag,h]
  simp [tag,h]

variable {u : Front} {s : Setup} {t x : ℝ}

theorem Data.echo (d : Data u s) (h : x ∈ window) (v : t ≤ 0.30) :
    |echo u t x| ≤ (if t < 0.2 then 0 else 0.12) * tag 0.05 0.14 x := by
  by_cases k : u.b ≤ t-x
  · have L : x ≤ 0.14 := by linarith only [v,k,d.levels.start]
    have W := Smooth.weight_mono u.b (show x ≤ u.b by linarith only [d.levels.start,L])
    rw [show Borel.weight u.b u.b = 0.055 by simp [Borel.weight]] at W
    have H : ep u x ≤ 0.235 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [W]⟩
    rw [NearPrice.echo,abs_mul,abs_of_nonneg (show 0 ≤ ep u x from sqrt_nonneg _),
      ite_eq_right (not_lt.mpr (by linarith only [h.1,k,d.levels.start])),
      tag,indicator_of_mem (show x ∈ Icc (0.05:ℝ) 0.14 from ⟨h.1,L⟩),mul_one]
    exact (mul_le_mul (d.levels.reflected _ (by linarith only [v,h.1])) H
      (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  rw [NearPrice.echo,(ref_piece u).off _ (fun j ↦ k j.1),zero_mul,abs_zero]
  exact mul_nonneg (by split <;> norm_num) (tag_range ..).1

theorem Data.proxy_echo (d : Data u s) (v : t ≤ 0.355) (x : ℝ) :
    |proxy x * NearPrice.echo u t x| ≤ (if t ≤ 0.30 then 0 else 0.34) * tag 0.16 0.195 x := by
  have P : 0 ≤ (if t ≤ 0.30 then 0 else 0.34) * tag 0.16 0.195 x :=
    mul_nonneg (by split <;> norm_num) (tag_range ..).1
  by_cases j : x ∈ Ioo b₀ 1
  · have X := d.pair.knot.trans j.1.le
    by_cases k : u.b ≤ t-x
    · have L : x ≤ 0.195 := by linarith only [v,k,d.levels.start]
      have W : ep u x ≤ 0.26 := by
        refine sqrt_le_iff.mpr ⟨by norm_num,?_⟩
        have E := (exp_le_exp.mpr (show 4*(x-u.b) ≤ 0.14 by linarith only [d.levels.start,L])).trans
          (Wide.approx_exp (by norm_num) (by norm_num)).2
        norm_num [Wide.approx] at E
        unfold Borel.weight
        linarith only [E]
      rw [abs_mul,NearPrice.echo,abs_mul,abs_of_nonneg (show 0 ≤ ep u x from sqrt_nonneg _),
        ite_eq_right (show ¬ t ≤ 0.30 by linarith only [k,X,d.levels.start]),
        tag,indicator_of_mem (show x ∈ Icc (0.16:ℝ) 0.195 from
          ⟨by linarith only [d.levels.start,X],L⟩),mul_one]
      have R := mul_le_mul (d.levels.reflected (t-x) (by linarith only [v,X,d.levels.start]))
        W (sqrt_nonneg _) (by norm_num)
      exact (mul_le_mul (height x) R (mul_nonneg (abs_nonneg _) (sqrt_nonneg _)) (by norm_num)).trans (by norm_num)
    rw [NearPrice.echo,(ref_piece u).off _ (fun a ↦ k a.1),zero_mul,mul_zero,abs_zero]
    exact P
  rw [proxy_support _ j,zero_mul,abs_zero]
  exact P

theorem Data.jump_cap (d : Data u s) (h : u.b ≤ x) :
    |proxy x * (1/u.m * em u x)| ≤ 7.01 := by
  have W := Smooth.weight_mono u.b h
  rw [show Borel.weight u.b u.b = 0.055 by simp [Borel.weight]] at W
  have E : em u x ≤ 4.265 :=
    (inv_le_comm₀ (sqrt_pos.mpr (weight_pos _ _)) (by norm_num)).mpr
      ((le_sqrt (by norm_num) (weight_pos _ _).le).mpr (by linarith only [W]))
  have H := (abs_sub_abs_le_abs_sub ..).trans d.levels.mass
  norm_num [baseN,denom] at H
  rw [abs_mul,abs_mul,abs_of_nonneg (em_nn u x)]
  have C := mul_le_mul (show |1/u.m| ≤ 0.641 by norm_num; linarith only [H]) E (em_nn _ _) (by norm_num)
  exact (mul_le_mul (height x) C (mul_nonneg (abs_nonneg _) (em_nn _ _))
    (by norm_num)).trans (by norm_num)

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.echo
#check @NearPrice.Data.proxy_echo
#check @NearPrice.Data.jump_cap
#print axioms NearPrice.Data.echo
#print axioms NearPrice.Data.proxy_echo
#print axioms NearPrice.Data.jump_cap
