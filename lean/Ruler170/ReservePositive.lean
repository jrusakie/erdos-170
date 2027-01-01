module

public import Ruler170.ReservePolynomial

/-! Positividad sobre todos los tests borelianos acotados, sin hipótesis de densidad. -/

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



def Positive (m : X) := ∀ f : Test, (∀ x, 0 ≤ f.val x) → 0 ≤ read f m

namespace Positive
variable {m n : X}

theorem plus (h : Positive m) (g : Positive n) : Positive (m+n) :=
  fun f a ↦ add_nonneg (h f a) (g f a)

theorem mul (h : Positive m) {a : ℝ} (p : 0 ≤ a) : Positive (a • m) :=
  fun f b ↦ mul_nonneg p (h f b)

theorem measure (μ : Measure ℝ) [IsFiniteMeasure μ] : Positive (lift μ) :=
  fun _ a ↦ integral_nonneg a

theorem avg (h : Positive m) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Positive (Borel.corr (lift μ) m) := by
  intro f a
  rw [← read_right]
  apply h
  intro x
  change 0 ≤ (mean μ f).val x
  rw [mean_apply]
  exact integral_nonneg fun _ ↦ a _

theorem cost (h : Positive m) (b : ℝ) (k : Tilt) : Positive (Affine.cost b k m) :=
  fun f a ↦ h.avg k.H (acting b f) (fun x ↦ mul_nonneg (mask_pos ..) (a x))

theorem density {b : ℝ} {f : Test} (h : ∀ x ∈ Icc b 1, 0 ≤ f.val x) :
    Positive (Affine.density b f) := by
  intro g a
  rw [Affine.density,signed_read]
  exact integral_nonneg fun x ↦ mul_nonneg (indicator_nonneg h _) (a _)

theorem loss (h : Positive m) : negative m = 0 := by
  obtain ⟨s,t,E⟩ := (Worst.maximum m).1
  have P := h (Branches.window s t)
    (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  obtain ⟨μ,ν,i,j,rfl,L⟩ := Worst.exact_mass m
  exact le_antisymm (E.trans_le (neg_nonpos.mpr P)) (measureReal_nonneg.trans L.ge)

end Positive

theorem minus_zero {m : X} : 0 ≤ negative m := by
  obtain ⟨μ,ν,i,j,_,L⟩ := Worst.exact_mass m
  exact measureReal_nonneg.trans L.ge

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.Positive.cost
#check @Reserve.Positive.density
#check @Reserve.Positive.loss
#print axioms Reserve.Positive.cost
#print axioms Reserve.Positive.density
#print axioms Reserve.Positive.loss
