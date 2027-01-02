module

public import Ruler170.GradientBody

/-!
# A certificate for a kernel with moving jumps

The tests use only the kernel, a regular density and finitely many
weighted line segments. In particular no unknown input signal occurs
in any field of the certificate.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Jet (K : Kernel) where
  regular : Array2
  count : ℕ
  jump : Fin count → Jump
  identity : ∀ a ∈ mesh, ∀ b ∈ mesh, a ≤ b →
    ∀ᵐ y ∂volume.restrict mesh, K.val b y - K.val a y =
      change regular a b y + ∑ i, (jump i).stepOn a b y

namespace Jet
variable {K : Kernel} (q : Jet K) {f : ℝ → ℝ} {a b d : ℝ}

def height := ∑ i, (q.jump i).cap
def corners (f : ℝ → ℝ) := ∑ i, (q.jump i).out f
def gradient (f : ℝ → ℝ) := body q.regular f + q.corners f

theorem corner_cost (u : Signal f) : Cost (q.corners f) q.height (Spectral.weight f) :=
  Cost.sum_cost (nonnegative f) (fun i ↦ (q.jump i).norm u)

theorem bound (u : Signal f) (e : 0 ≤ d) (t : q.regular.hs ≤ d^2) :
    Cost (q.gradient f) (d+q.height) (Spectral.weight f) :=
  (body_cost q.regular u e t).plus_cost (nonnegative f) (q.corner_cost u)

theorem combine (u : Frame f) (l : a ∈ mesh) (r : b ∈ mesh) :
    (∫ y, f y * (change q.regular a b y + ∑ i, (q.jump i).stepOn a b y)) =
    ∫ t in Ioc a b, q.gradient f t := by
  simp only [gradient,corners,Pi.add_apply,Finset.sum_apply,mul_add,Finset.mul_sum]
  have E := fun i ↦ (q.jump i).integrable u.signal a b
  have H := fun i ↦ ((q.jump i).signal u.signal).first.integrableOn (s := Ioc a b)
  rw [integral_add (change_int q.regular u.signal a b) (integrable_finsetSum _ (fun i _ ↦ E i)),
    integral_finsetSum _ (fun i _ ↦ E i),exchange q.regular u l r,
    integral_add (body_signal q.regular u.signal).first.integrableOn
      (integrable_finsetSum _ (fun i _ ↦ H i)),
    integral_finsetSum _ (fun i _ ↦ H i)]
  simp_rw [Jump.exchange]

end Jet
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Jet.combine
