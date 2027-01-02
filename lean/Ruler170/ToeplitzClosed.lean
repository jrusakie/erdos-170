module

public import Ruler170.ToeplitzModes

/-!
# The two closed kernels in the certificate
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

def mode (a y z t : ℝ) := a * (ray y t * ray z t)

theorem mode_cont (a y z : ℝ) : Continuous (mode a y z) :=
  continuous_const.mul ((continuous_ray _).mul (continuous_ray _))

theorem eval_mode (a y z : ℝ) : eval (mode a y z) = a * ((S (z-y)+S (z+y))/(2*π)) := by
  rw [← pair,eval,eval]
  exact intervalIntegral.integral_const_mul a _

theorem eval_pair {f g : ℝ → ℝ} (p : Continuous f) (q : Continuous g) :
    eval (fun t ↦ f t + g t) = eval f + eval g :=
  intervalIntegral.integral_add (p.intervalIntegrable _ _) (q.intervalIntegrable _ _)

def K (z : ℝ) :=
  (c*S z + (S (z-2*s₀)+S (z+2*s₀))/4) / π

def B (z : ℝ) :=
  ((c^2+1/8)*S z + c/2*(S (z-2*s₀)+S (z+2*s₀)) + (S (z-4*s₀)+S (z+4*s₀))/16) / π

theorem closed (z : ℝ) : wave z = K z := by
  have E : wave z = eval (fun t ↦ mode c 0 z t + mode (1/2) (2*s₀) z t) := by
    unfold wave
    apply window (fun t h ↦ by rw [band_off t h,zero_mul])
    intro t h
    rw [inside h]
    simp only [mode,ray,mul_zero,cos_zero,one_mul]
    ring
  rw [E,eval_pair (mode_cont ..) (mode_cont ..),eval_mode,eval_mode,sub_zero,add_zero,K]
  have p := pi_pos
  field_simp
  ring

theorem closed_square (z : ℝ) : twin z = B z := by
  have E : twin z = eval (fun t ↦ mode (c^2+1/8) 0 z t + mode c (2*s₀) z t +
      mode (1/8) (4*s₀) z t) := by
    unfold twin
    apply window (fun t h ↦ by rw [band_off t h]; norm_num)
    intro t h
    rw [squared h]
    simp only [mode,ray,mul_zero,cos_zero,one_mul]
    ring
  have H : Continuous (fun t ↦ mode (c^2+1/8) 0 z t + mode c (2*s₀) z t) :=
    (mode_cont _ _ _).add (mode_cont _ _ _)
  rw [E,eval_pair H (mode_cont ..),
    eval_pair (mode_cont ..) (mode_cont ..),eval_mode,eval_mode,eval_mode,sub_zero,add_zero,B]
  have p := pi_pos
  field_simp
  ring

def D (i j : Cell) :=
  dx/π^2 * (2*B (lag i j) - B (lag i j-dx) - B (lag i j+dx))

theorem D_eq : D = entry := by
  funext i j
  simp only [D,entry,closed_square]

theorem certified : Toeplitz kernelB.operator D := D_eq.symm ▸ omitted

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.certified
