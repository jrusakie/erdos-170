module

public import Ruler170.LawSwing

/-! Soporte y paridad del filtrado con factores pares firmados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem scale_filter (m : Factor) (a : ℝ) (f : Test) (x : ℝ) :
    m.apply (a • f).val x = a*m.apply f.val x := by
  simp only [Factor.apply,Pi.sub_apply,← Switch.spread_eq,Means.smul]
  change a*(mean m.pos f).val x-a*(mean m.neg f).val x =
    a*((mean m.pos f).val x-(mean m.neg f).val x)
  ring

theorem shift_filter (m : Factor) (s : ℝ) (f : Test) (x : ℝ) :
    m.apply (shift s f).val x = m.apply f.val (x-s) := by
  simp only [Factor.apply,Pi.sub_apply,← Switch.spread_eq,Means.translate]
  rfl

theorem root_offset (b c x : ℝ) :
    √(Borel.weight b x) = exp (2*(x-c)) * √(Borel.weight b c) := by
  simpa only [sub_sub_cancel,show -2*(c-x) = 2*(x-c) by ring] using root_shift b c (c-x)

theorem swing_offset (b a e c x : ℝ) :
    swing (a*(√(Borel.weight b c))⁻¹) (e*√(Borel.weight b c)) (x-c) =
      a*(√(Borel.weight b x))⁻¹-e*√(Borel.weight b x) := by
  rw [swing,root_offset b c x,neg_mul,exp_neg,mul_inv]
  ring

variable {k : Tilt} (p : Profiles k)

theorem filtered_off {f : ℝ → ℝ} (s : ∀ x, 0.05 ≤ |x| → f x = 0)
    (i : Fin 2) (x : ℝ) (h : 0.105 ≤ |x|) : (p.N i).apply f x = 0 := by
  have E {μ : Measure ℝ} (a : Shares.confined p.width μ) : spread μ f x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [a] with z hz
    refine s _ ?_
    have N : |z| ≤ p.width := abs_le.mpr hz
    have I : |x| ≤ |x-z| + |z| := by simpa only [sub_add_cancel] using abs_add_le (x-z) z
    linarith only [N,I,h,p.cap]
  rw [Factor.apply,Pi.sub_apply,E (p.fits i).1,E (p.fits i).2,sub_zero]

theorem filtered_odd {f : ℝ → ℝ} (ev : p.Even) (h : Signal f)
    (j : ∀ᵐ x, f (-x) = -f x) (s : ∀ x, 0.05 ≤ |x| → f x = 0)
    (i : Fin 2) : Local ((p.N i).apply f) := by
  refine ⟨h.apply _,filtered_off p s i,?_⟩
  filter_upwards [spread_odd _ (ev i).1 h.good.meas j,spread_odd _ (ev i).2 h.good.meas j]
    with x hx hy
  rw [Factor.apply,Pi.sub_apply,Pi.sub_apply,hx,hy]
  ring

theorem filtered_even {f : ℝ → ℝ} (ev : p.Even) (h : Signal f)
    (j : ∀ x, f (-x) = f x) (s : ∀ x, 0.05 ≤ |x| → f x = 0)
    (i : Fin 2) : Local ((p.N i).apply f) := by
  refine ⟨h.apply _,filtered_off p s i,ae_of_all _ fun x ↦ ?_⟩
  rw [Factor.apply,Pi.sub_apply,Pi.sub_apply,flip_spread _ (ev i).1 _ h.good.meas,
    flip_spread _ (ev i).2 _ h.good.meas]
  simp only [j,spread]

theorem Local.turn {f : ℝ → ℝ} (m : Local f) : Local (Wide.turn f) := by
  refine ⟨Wide.turn_signal m.regular,fun x h ↦ m.short _ (by rwa [abs_neg]),?_⟩
  filter_upwards [m.parity] with x hx
  simpa only [Wide.turn,neg_neg] using hx.symm

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.scale_filter
#check @Law.shift_filter
#check @Law.swing_offset
#check @Law.filtered_odd
#check @Law.filtered_even
#check @Law.Local.turn
#print axioms Law.scale_filter
#print axioms Law.shift_filter
#print axioms Law.swing_offset
#print axioms Law.filtered_odd
#print axioms Law.filtered_even
#print axioms Law.Local.turn
