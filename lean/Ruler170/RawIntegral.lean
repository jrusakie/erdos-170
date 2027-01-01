module

public import Ruler170.RawError

/-! Costo cuadrático del desplazamiento de los nudos incluso cuando se solapan. -/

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

theorem strip_usable {b : ℝ} (h : b ≤ b₀) (t : ℝ) :
    Integrable (fun x ↦ strip b x + strip b (x+t)) ∧
    (∫ x in box, strip b x + strip b (x+t)) ≤ 2*(b₀-b) := by
  have E : Integrable (strip b) :=
    (integrableOn_const (s := Ico b b₀) (by simp)).integrable_indicator measurableSet_Ico
  have H : (∫ x, strip b x) = b₀-b := by
    unfold strip
    rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_Ico_of_le h]
  have F : Integrable (fun x ↦ strip b (x+t)) := E.comp_add_right t
  refine ⟨E.add F,(setIntegral_le_integral (E.add F)
    (ae_of_all _ fun x ↦ add_nonneg (strip_nn b x) (strip_nn b (x+t)))).trans ?_⟩
  simp only [Pi.add_apply,integral_add E F,integral_add_right_eq_self (strip b) t,H]
  linarith

def Inside (q : ℝ → ℝ) := ∀ x ∉ Ioo b₀ 1, q x = 0

def area (f : ℝ → ℝ) := ∫ x in box, (f x)^2

variable {u : Front} {f g a : ℝ → ℝ} {q t : ℝ}

theorem Pair.integrate (c : Pair u f g) (p : Gap.Ends u)
    (ht : t ∈ Ioo (0:ℝ) u.b) (hq : |exp (-2*t)-q| ≤ 0.00002)
    (s : Signal a) (z : Inside a)
    (i : IntegrableOn (fun x ↦ ((move f g q t-a) x)^2) box) :
    Spectral.weight (raw u t-a) ≤ 1.1 * area (move f g q t-a) + 0.0000071 := by
  have j := strip_usable c.knot t
  have H (x : ℝ) (h : x ∉ Icc (u.b-0.055) (1+0.055)) : (raw u t-a) x = 0 := by
    have r : x ∉ Ioo b₀ 1 := fun k ↦ h ⟨by linarith only [c.knot,k.1],by linarith only [k.2]⟩
    rw [Pi.sub_apply,off _ _ h,z _ r,sub_zero]
  have X : Function.support (fun x ↦ ((raw u t-a) x)^2) ⊆ box := by
    intro x h
    by_cases v : x ∈ Icc (u.b-0.055) (1+0.055)
    · exact ⟨by linarith only [p.start,v.1],by linarith only [v.2]⟩
    exact False.elim (h (by change ((raw u t-a) x)^2 = 0; rw [H _ v]; norm_num))
  have J : Signal (raw u t) := screen_ok _ _ _ _
  have K : IntegrableOn (fun _ : ℝ ↦ (0.00000704:ℝ)) box := integrableOn_const (by simp [box])
  have U := i.const_mul (1.1:ℝ)
  have V := j.1.integrableOn (s := box) |>.const_mul (33:ℝ)
  rw [Spectral.weight,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box)
    (fun x hx ↦ Function.notMem_support.mp (mt (@X x) hx))]
  refine (setIntegral_mono_on (J.sub s).regular.second.integrableOn ((U.add K).add V)
    measurableSet_Icc ?_).trans ?_
  · intro x _
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases v : x ∈ Icc (u.b-0.055) (1+0.055)
    · apply square_error
      rw [sub_sub_sub_cancel_right]
      exact c.within p ht hq v
    rw [show raw u t x - a x = 0 from H _ v]
    norm_num only [zero_pow (by decide : 2 ≠ 0)]
    have w := strip_nn u.b x
    have := strip_nn u.b (x+t)
    positivity
  rw [integral_add' (U.add K) V,integral_add' U K,integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul]
  have m : volume.real box = 0.955 := by
    rw [box,Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [m,area]
  linarith only [j.2,c.narrow]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.strip_usable
#check @RawPrice.Pair.integrate
#print axioms RawPrice.strip_usable
#print axioms RawPrice.Pair.integrate
