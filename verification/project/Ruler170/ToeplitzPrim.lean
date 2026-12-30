module

public import Ruler170.ToeplitzClosed

/-!
# Primitives of the sine kernel at all points, including zero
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

def Si (x : ℝ) := ∫ u in (0:ℝ)..x, Real.sinc u

def SiΩ (x : ℝ) := Si (Ω*x)
def H₀ (x : ℝ) := x*SiΩ x + cos (Ω*x)/Ω

theorem si_diff (x : ℝ) : HasDerivAt Si (Real.sinc x) x := by
  apply intervalIntegral.integral_hasDerivAt_right (continuous_sinc.intervalIntegrable _ _)
  · exact continuous_sinc.continuousOn.stronglyMeasurableAtFilter isOpen_univ x (mem_univ _)
  exact continuous_sinc.continuousAt

theorem inner_diff (x : ℝ) : HasDerivAt SiΩ (S x) x := by
  convert (si_diff (Ω*x)).comp x ((hasDerivAt_id' x).const_mul Ω) using 1
  · rfl
  unfold S
  ring

theorem product_sine (x : ℝ) : x*S x = sin (Ω*x) := by
  by_cases e : x = 0
  · simp [e]
  rw [off e,mul_div_cancel₀ _ e]

theorem outer_diff (x : ℝ) : HasDerivAt H₀ (SiΩ x) x := by
  have t := omega_pos
  convert ((hasDerivAt_id' x).mul (inner_diff x)).add
    (((hasDerivAt_id' x).const_mul Ω).cos.div_const Ω) using 1
  · rfl
  rw [← product_sine]
  field_simp
  ring

def channels (F : ℝ → ℝ) (x : ℝ) :=
  (c*F x + (F (x-2*s₀)+F (x+2*s₀))/4) / π

theorem diff_channels {F G : ℝ → ℝ} (u : ∀ t, HasDerivAt F (G t) t) (x : ℝ) :
    HasDerivAt (channels F) (channels G x) x := by
  have l := (u (x-2*s₀)).comp x ((hasDerivAt_id' x).sub_const (2*s₀))
  have r := (u (x+2*s₀)).comp x ((hasDerivAt_id' x).add_const (2*s₀))
  convert (((u x).const_mul c).add ((l.add r).div_const 4)).div_const π using 1
  · rfl
  simp [channels]

def H := channels H₀
def G := channels SiΩ

theorem H_diff (x : ℝ) : HasDerivAt H (G x) x := diff_channels outer_diff x

theorem G_diff (x : ℝ) : HasDerivAt G (wave x) x := by
  rw [closed]
  exact diff_channels inner_diff x

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.G_diff
