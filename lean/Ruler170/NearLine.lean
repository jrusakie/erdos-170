module

public import Ruler170.NearExact

/-! El término lineal sin la cabeza ni el reflejo para ambos signos de la combinación. -/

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


def line (u : Front) (t x : ℝ) := proxy x * (fall u t x + rise u t x)

variable {u : Front} {s : Setup} {t x : ℝ}

theorem Data.line_error (d : Data u s) (h : t ∈ Icc (0.105:ℝ) 0.355) (m : x ∈ window) :
    |line u t x - density s t x .axis| ≤ 0.00095 + 77*strip u.b (x-t) := by
  rw [line,density,d.axis,← mul_sub]
  by_cases a : x ∈ Ioo b₀ 1
  · have V := d.rise h m (by linarith only [a.1,h.1])
    rw [add_sub_add_comm,abs_mul]
    have K := (abs_add_le ..).trans (add_le_add (d.fall h m) V)
    exact (mul_le_mul (height x) K (abs_nonneg _) (by norm_num)).trans
      (by linarith only [strip_nn u.b (x-t)])
  rw [proxy_support _ a,zero_mul,abs_zero]
  have := strip_nn u.b (x-t)
  positivity

theorem Data.line_paid (d : Data u s) (h : t ∈ Icc (0.105:ℝ) 0.355) (a : ℝ) :
    Paid (fun x ↦ a*line u t x) (a*fit s.high t + |a| * 0.0023) := by
  have E := d.tables.projection t h
  have P : Paid (fun x ↦ a*density s t x .axis) (a*fit s.high t + |a| * 0.0012) := by
    refine paid (E.1.const_mul a) ?_
    rw [integral_const_mul]
    have R := (le_abs_self (a*(areaAt s .axis t-fit s.high t))).trans
      ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left E.2 (abs_nonneg a)))
    unfold areaAt at R
    linarith only [R]
  have Q := ((paid_const 0.00095).add
    ((d.strip_paid t).scale (by norm_num : (0:ℝ) ≤ 77))).scale (abs_nonneg a)
  refine (P.add Q).mono ?_ (by linarith only [abs_nonneg a])
  intro x m
  have K := (le_abs_self (a*(line u t x-density s t x .axis))).trans
    ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (d.line_error h m) (abs_nonneg a)))
  linarith only [K]

theorem Data.line_pair (d : Data u s) (p : t ∈ Icc u.b 0.30) {z : ℝ} (q : |z| ≤ 0.055) :
    Paid (fun x ↦ 2*line u t x - line u (t+z) x - line u (t-z) x) (0.0092 + 29*z^2) := by
  have l := d.levels.start.trans p.1
  obtain ⟨L,R⟩ := abs_le.mp q
  have P := d.line_paid (t := t) ⟨by linarith only [l],by linarith only [p.2]⟩ 2
  have Q := d.line_paid (t := t+z) ⟨by linarith only [l,L],by linarith only [p.2,R]⟩ (-1)
  have V := d.line_paid (t := t-z) ⟨by linarith only [l,R],by linarith only [p.2,L]⟩ (-1)
  refine ((P.add Q).add V).mono (fun x _ ↦ by linarith) ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<2),abs_neg,abs_one]
  linarith only [bend s.high l z]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.line_error
#check @NearPrice.Data.line_paid
#check @NearPrice.Data.line_pair
#print axioms NearPrice.Data.line_error
#print axioms NearPrice.Data.line_paid
#print axioms NearPrice.Data.line_pair
