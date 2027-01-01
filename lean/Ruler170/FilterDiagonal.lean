module

public import Ruler170.FilterFourier

/-! Identidad de Gram para dos diferencias de traslaciones y la diagonal del núcleo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def move (f : ℝ → ℝ) (x : ℝ) := fun z ↦ f (z+x)
def inc (n : Pair) (x : ℝ) : Signals := fun i ↦ move (n i) x - move (n i) (-x)

theorem move_signal {f : ℝ → ℝ} (s : Signal f) (x : ℝ) : Signal (move f x) :=
  ⟨s.good.comp (measurable_id.add measurable_const),s.first.comp_add_right x⟩

theorem move_dot (f : ℝ → ℝ) (x y : ℝ) :
    dot (move f x) (move f y) = Stationary.corr f f (x-y) := by
  rw [Shares.symm,dot,Stationary.corr,← integral_add_right_eq_self (fun z ↦ f z*f (z+(x-y))) y]
  simp only [move,show ∀ z, z+y+(x-y) = z+x from fun z ↦ by ring]

theorem sub_dot {f g h : ℝ → ℝ} (s : Signal f) (t : Signal g) (u : Signal h) :
    dot (f-g) h = dot f h - dot g h := by
  rw [Shares.symm,dot_sub u s t,Shares.symm h f,Shares.symm h g]

variable {n : Pair} (s : ∀ i, Shape (n i))

include s

theorem valid_inc (x : ℝ) : Shares.Valid (inc n x) :=
  fun i ↦ (move_signal (s i).regular x).sub (move_signal (s i).regular (-x))

theorem inc_dot (x y : ℝ) :
    Shares.pairing (inc n x) (inc n y) = 2*(kernel n 0 (x-y) - kernel n 0 (x+y)) := by
  have P (i : Fin 2) (z : ℝ) := move_signal (s i).regular z
  have E : Shares.pairing (inc n x) (inc n y) =
      (kernel n 0 (x-y) - kernel n 0 (x- -y)) -
      (kernel n 0 (-x-y) - kernel n 0 (-x- -y)) := by
    simp only [Shares.pairing,inc,kernel,tilted_zero,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_dot (P i x) (P i (-x)) ((P i y).sub (P i (-y))),
      dot_sub (P i x) (P i y) (P i (-y)),dot_sub (P i (-x)) (P i y) (P i (-y))]
    simp only [move_dot]
  rw [E,sub_neg_eq_add,show -x-y = -(x+y) by ring,show -x- -y = -(x-y) by ring,
    kernel_even,kernel_even]
  ring

theorem inc_power (x : ℝ) : Shares.power (inc n x) = 2*(kernel n 0 0 - kernel n 0 (2*x)) := by
  have E := inc_dot s x x
  rw [sub_self,← two_mul] at E
  simpa only [Shares.pairing,Shares.power,Shares.square] using E

theorem kernel_top (x : ℝ) : kernel n 0 x ≤ kernel n 0 0 := by
  have E := power_pos (inc n (x/2))
  rw [inc_power s,show 2*(x/2) = x by ring] at E
  linarith only [E]

theorem kernel_schwarz (x y : ℝ) :
    (kernel n 0 (x-y) - kernel n 0 (x+y))^2 ≤
      (kernel n 0 0 - kernel n 0 (2*x))*(kernel n 0 0 - kernel n 0 (2*y)) := by
  have H := Ruler170.Affine.schwarz (valid_inc s x) (valid_inc s y)
  rw [inc_dot s,inc_power s,inc_power s] at H
  linarith only [H]

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.inc_dot
#check @Filtration.inc_power
#check @Filtration.kernel_top
#check @Filtration.kernel_schwarz
#print axioms Filtration.inc_dot
#print axioms Filtration.inc_power
#print axioms Filtration.kernel_top
#print axioms Filtration.kernel_schwarz
