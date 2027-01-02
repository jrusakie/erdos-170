module

public import Ruler170.NearJump

/-! Lectura puntual de la señal en el eje y en la ventana desplazada. -/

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


def traceAt (u : Front) (t w z : ℝ) :=
  screen u.b w (shift z (u.third t - trim u t)) (shift z (u.fourth t))

theorem trace_ok (u : Front) (t w z : ℝ) : Signal (traceAt u t w z) := screen_ok ..

variable {u : Front} {s : Setup} {t x z w : ℝ}

theorem Data.third (d : Data u s) (h : t ∈ Icc u.b 0.30) (k : x ∈ Icc (u.b-0.11) 1.11) :
    (u.third t - trim u t).val x =
      (if u.b ≤ x then 1/u.m else 0) - (if u.b ≤ x-t then u.adjusted.val (x-t) else 0) := by
  rw [sub_val]
  rcases le_or_gt u.b x with a|a
  · rw [trim_off t (fun j ↦ j.2.not_ge a),sub_zero,d.levels.first t h x ⟨a,k.2⟩,ite_eq_left a]
  rw [trim_on t ⟨k.1,a⟩,sub_self,ite_eq_right a.not_ge,
    ite_eq_right (show ¬u.b ≤ x-t by linarith only [d.levels.start,a,h.1]),sub_zero]

theorem fourth (u : Front) (t x : ℝ) :
    (u.fourth t).val x = u.shape.val (x+t) + u.shape.val (t-x) := by
  rw [Front.fourth,add_val,mirrorAt_apply]
  exact congrArg (· + u.shape.val (t-x)) (congrArg u.shape.val (sub_neg_eq_add x t))

theorem trace_inside (h : x ∈ Icc (u.b-w) (1+w)) (t z : ℝ) :
    traceAt u t w z x =
      em u x * (u.third t-trim u t).val (x-z) + ep u x * (u.fourth t).val (x-z) := by
  rw [traceAt,screen,lo,hi,indicator_of_mem h,indicator_of_mem h]
  rfl

theorem trace_off (h : x ∉ Icc (u.b-w) (1+w)) (t z : ℝ) :
    traceAt u t w z x = 0 := by
  rw [traceAt,screen,lo,hi,indicator_of_notMem h,indicator_of_notMem h,zero_mul,zero_mul,add_zero]

theorem Data.on_axis (d : Data u s) (h : t ∈ Icc u.b 0.30) (q : |z| ≤ 0.055)
    (n : 0 ≤ w) (j : x ∈ Ioo b₀ 1) :
    traceAt u t w z x = frontGate u z x + NearPrice.fall u (t+z) x +
      NearPrice.rise u (t-z) x + NearPrice.echo u (t+z) x := by
  have H := d.pair.knot.trans j.1.le
  obtain ⟨L,R⟩ := abs_le.mp q
  rw [trace_inside (show x ∈ Icc (u.b-w) (1+w) from
    ⟨by linarith only [H,n],by linarith only [n,j.2]⟩),d.third h
      ⟨by linarith only [R,H],by linarith only [j.2,L]⟩,fourth,frontGate,NearPrice.fall,
      NearPrice.rise,NearPrice.echo,show x-z-t=x-(t+z) by ring,show x-z+t=x+(t-z) by ring,
      show t-(x-z)=t+z-x by ring]
  split_ifs <;> ring

theorem Data.translated (d : Data u s) (h : t ∈ Icc u.b 0.30) (q : |z| ≤ 0.055)
    (p : w ≤ 0.055) (j : x+z ∈ Icc (u.b-w) (1+w)) :
    traceAt u t w z (x+z) = F u t x * exp (-2*z) + G u t x * exp (2*z) := by
  obtain ⟨L,R⟩ := abs_le.mp q
  have A : em u (x+z) = exp (-2*z) * em u x := by
    simpa only [em,add_sub_cancel_right] using (left_ratio u.b (x+z) z).symm
  have B : ep u (x+z) = exp (2*z) * ep u x := by
    simpa only [ep,add_neg_cancel_right,neg_mul_neg] using (right_ratio u.b (x+z) (-z)).symm
  rw [trace_inside j,add_sub_cancel_right,d.third h ⟨by linarith only [p,R,j.1],
    by linarith only [p,L,j.2]⟩,fourth,A,B,F,G,headTerm,NearPrice.fall,NearPrice.rise,NearPrice.echo]
  split_ifs <;> ring

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.third
#check @NearPrice.Data.on_axis
#check @NearPrice.Data.translated
#print axioms NearPrice.Data.third
#print axioms NearPrice.Data.on_axis
#print axioms NearPrice.Data.translated
