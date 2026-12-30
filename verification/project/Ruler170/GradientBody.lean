module

public import Ruler170.GradientMasked

/-!
# Hilbert--Schmidt control and exchange of the regular integrals
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable (A : Array2) {f : ℝ → ℝ} {a b d : ℝ}

theorem body_cost (u : Signal f) (p : 0 ≤ d) (r : A.hs ≤ d^2) :
    Cost (body A f) d (Spectral.weight f) := by
  refine ⟨body_signal A u,p,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right r (nonnegative f))
  have I : Integrable (fun z : ℝ × ℝ ↦ A.masked z^2) (volume.prod volume) := A.masked_int
  rw [← A.masked_sq,plane,integral_prod _ I,← integral_mul_const]
  apply integral_mono (body_signal A u).regular.second (I.integral_prod_left.mul_const _)
  intro x
  exact (schwarz u (row A x)).trans_eq (mul_comm ..)

def change (a b y : ℝ) := ∫ x in Ioc a b, A.val x y

theorem joint (u : Signal f) (a b : ℝ) :
    Integrable (Function.uncurry fun x y ↦ f y * A.val x y)
      ((volume.restrict (Ioc a b)).prod volume) := by
  obtain ⟨C,c⟩ := A.bound
  have E : Integrable (fun _ ↦ (1:ℝ)) (volume.restrict (Ioc a b)) := integrable_const _
  change Integrable (fun z : ℝ × ℝ ↦ f z.2 * A.val z.1 z.2) _
  simpa only [one_mul,Function.uncurry] using (E.mul_prod u.first).mul_bdd (c := C)
    A.meas.aestronglyMeasurable (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c z.1 z.2))

theorem change_int (u : Signal f) (a b : ℝ) :
    Integrable fun y ↦ f y * change A a b y := by
  have e := (joint A u a b).integral_prod_right
  simpa only [Function.uncurry,integral_const_mul,change] using e

theorem body_eq (u : Frame f) {x : ℝ} (t : x ∈ mesh) :
    body A f x = ∫ y, f y * A.val x y := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases e : y ∈ mesh
  · rw [Array2.masked,indicator_of_mem (show (x,y) ∈ box from ⟨t,e⟩)]
    rfl
  simp [u.off y e]

theorem exchange (u : Frame f) (l : a ∈ mesh) (r : b ∈ mesh) :
    (∫ y, f y * change A a b y) = ∫ x in Ioc a b, body A f x := by
  unfold change
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (joint A u.signal a b)]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun x hx ↦ (body_eq A u ⟨l.1.trans hx.1.le,hx.2.trans r.2⟩).symm

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.exchange
