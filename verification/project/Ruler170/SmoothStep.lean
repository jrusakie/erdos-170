module

public import Ruler170.SmoothSplit

/-! Forma del escalón trasladado. Las dos fronteras se distinguen antes de integrar. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

structure Narrow (f : ℝ → ℝ) : Prop where
  regular : Signal f
  short : ∀ x, 0.055 < |x| → f x = 0
  parity : ∀ᵐ x, f (-x)^2 = f x^2

theorem Narrow.localize {f : ℝ → ℝ} (h : Narrow f) : Law.Local f :=
  ⟨h.regular,fun x a ↦ h.short x (by linarith only [a]),h.parity⟩

def stair (z : ℝ) := (zig Law.step z).val

theorem stair_sq (z x : ℝ) : stair z x ^ 2 = Law.strip z x := by
  have E := Law.strip_sign x z
  rw [sub_neg_eq_add,add_comm] at E
  rw [stair,zig_val,Shift.second,E,mul_pow]
  unfold Law.strip
  simp only [indicator]
  split_ifs <;> norm_num

theorem stair_weight (z : ℝ) : Spectral.weight (stair z) = 2*|z| := by
  simp only [Spectral.weight,stair_sq,Law.strip_area]

theorem stair_narrow {z : ℝ} (h : |z| ≤ 0.055) : Narrow (stair z) := by
  have V (x : ℝ) (a : 0.055 < |x|) : stair z x = 0 := by
    have H : x ∉ Ico (-|z|) |z| := fun j ↦
      a.not_ge ((abs_le.mpr ⟨j.1,j.2.le⟩).trans h)
    exact sq_eq_zero_iff.mp ((stair_sq z x).trans (indicator_of_notMem H _))
  refine ⟨⟨Borel.good _,?_⟩,V,?_⟩
  · have c : Function.support (stair z) ⊆ Icc (-0.055:ℝ) 0.055 := by
      intro x hx
      exact abs_le.mp (le_of_not_gt fun a ↦ hx (V x a))
    exact (integrableOn_iff_integrable_of_support_subset c).mp ((Borel.good _).integrable _)
  filter_upwards [volume.ae_ne (-|z|), volume.ae_ne |z|] with x a b
  rw [stair_sq,stair_sq,Law.strip,Law.strip]
  have C : -x ∈ Ico (-|z|) |z| ↔ x ∈ Ico (-|z|) |z| := by
    rw [mem_Ico,mem_Ico]
    constructor
    · rintro ⟨l,r⟩
      exact ⟨by linarith only [r],lt_of_le_of_ne (by linarith only [l]) b⟩
    rintro ⟨l,r⟩
    exact ⟨by linarith only [r],by linarith only [lt_of_le_of_ne l (Ne.symm a)]⟩
  simp only [indicator,C]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.stair_sq
#check @Smooth.stair_weight
#check @Smooth.stair_narrow
#print axioms Smooth.stair_sq
#print axioms Smooth.stair_weight
#print axioms Smooth.stair_narrow
