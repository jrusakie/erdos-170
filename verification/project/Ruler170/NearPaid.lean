module

public import Ruler170.NearEcho

/-! Mayores integrables en la ventana fija. El coste del cambio de nudo se cobra una vez por salto. -/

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


def Paid (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g window ∧ (∀ x ∈ window, f x ≤ g x) ∧ (∫ x in window, g x) ≤ a

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem paid (i : IntegrableOn f window) (e : (∫ x in window, f x) ≤ a) : Paid f a :=
  ⟨f,i,fun _ _ ↦ le_rfl,e⟩

theorem Paid.integral (p : Paid f a) (i : IntegrableOn f window) :
    (∫ x in window, f x) ≤ a := by
  obtain ⟨h,j,k,l⟩ := p
  exact (setIntegral_mono_on i j measurableSet_Icc k).trans l

theorem Paid.mono (p : Paid f a) (h : ∀ x ∈ window, g x ≤ f x) (q : a ≤ b) : Paid g b := by
  obtain ⟨v,j,k,l⟩ := p
  exact ⟨v,j,fun x t ↦ (h x t).trans (k x t),l.trans q⟩

theorem Paid.add (p : Paid f a) (q : Paid g b) :
    Paid (fun x ↦ f x + g x) (a+b) := by
  obtain ⟨v,j,k,l⟩ := p
  obtain ⟨w,J,K,L⟩ := q
  refine ⟨_,j.add J,fun x h ↦ add_le_add (k x h) (K x h),?_⟩
  rw [integral_add' j J]
  exact add_le_add l L

theorem Paid.scale (p : Paid f a) {z : ℝ} (h : 0 ≤ z) :
    Paid (fun x ↦ z*f x) (z*a) := by
  obtain ⟨v,j,k,l⟩ := p
  refine ⟨_,j.const_mul z,fun x t ↦ mul_le_mul_of_nonneg_left (k x t) h,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left l h

theorem paid_const (c : ℝ) : Paid (fun _ ↦ c) (1.06*c) := by
  refine paid (integrableOn_const (by simp [window])) ?_
  rw [setIntegral_const,smul_eq_mul,window,Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem paid_tag (h : a ≤ b) : Paid (tag a b) (b-a) := by
  have E : Integrable (tag a b) :=
    (integrableOn_const (s := Icc a b) (by simp)).integrable_indicator measurableSet_Icc
  refine paid E.integrableOn ((setIntegral_le_integral E
    (ae_of_all _ fun x ↦ (tag_range a b x).1)).trans ?_)
  rw [tag,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Icc_of_le h]

theorem Data.strip_paid {u : Front} {s : Setup} (d : Data u s) (t : ℝ) :
    Paid (fun x ↦ strip u.b (x-t)) 1e-30 := by
  have E : Integrable (strip u.b) :=
    (integrableOn_const (s := Ico u.b b₀) (by simp)).integrable_indicator measurableSet_Ico
  have F : Integrable (fun x ↦ strip u.b (x-t)) := by
    simpa only [sub_eq_add_neg] using E.comp_add_right (-t)
  refine paid F.integrableOn ((setIntegral_le_integral F
    (ae_of_all _ fun x ↦ strip_nn u.b (x-t))).trans ?_)
  simp only [sub_eq_add_neg,integral_add_right_eq_self (strip u.b) (-t)]
  unfold strip
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ico_of_le d.pair.knot]
  exact d.pair.narrow

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Paid.mono
#check @NearPrice.Paid.scale
#check @NearPrice.paid_tag
#check @NearPrice.Data.strip_paid
#print axioms NearPrice.Paid.mono
#print axioms NearPrice.Paid.scale
#print axioms NearPrice.paid_tag
#print axioms NearPrice.Data.strip_paid
