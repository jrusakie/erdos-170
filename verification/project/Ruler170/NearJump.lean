module

public import Ruler170.NearLine

/-! Los dos escalones desplazados en sentidos opuestos y la corrección por el reflejo. -/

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


def frontGate (u : Front) (z x : ℝ) :=
  if u.b ≤ x-z then 1/u.m * em u x else 0

def tollEcho (t : ℝ) : ℝ := if t < 0.2 then 0 else 0.024

variable {u : Front} {s : Setup} {t z : ℝ}

theorem Data.gate_pair (d : Data u s) (z : ℝ) :
    Paid (fun x ↦ proxy x * (2*headTerm u x - frontGate u z x - frontGate u (-z) x))
      (7.01 * |z|) := by
  have B := paid_tag (show u.b ≤ u.b+|z| from le_add_of_nonneg_right (abs_nonneg _))
  refine (B.scale (by norm_num : (0:ℝ) ≤ 7.01)).mono ?_ (by linarith)
  intro x _
  by_cases a : x ∈ Ioo b₀ 1
  · have H := d.pair.knot.trans a.1.le
    rw [headTerm,ite_eq_left H,frontGate,frontGate,sub_neg_eq_add]
    by_cases h : x ∈ Icc u.b (u.b+|z|)
    · rw [tag,indicator_of_mem h,mul_one]
      have E := (le_abs_self _).trans (d.jump_cap H)
      split_ifs <;> linarith
    have L : u.b+|z| < x := lt_of_not_ge (fun e ↦ h ⟨H,e⟩)
    rw [tag,indicator_of_notMem h,ite_eq_left (show u.b ≤ x-z by linarith only [L,le_abs_self z]),
      ite_eq_left (show u.b ≤ x+z by linarith only [L,neg_le_abs z])]
    linarith
  rw [proxy_support _ a,zero_mul]
  exact mul_nonneg (by norm_num) (tag_range ..).1

theorem Data.echo_pair (d : Data u s) (p : t ≤ 0.30) (q : |z| ≤ 0.055) :
    Paid (fun x ↦ proxy x * (2*NearPrice.echo u t x -
      NearPrice.echo u (t+z) x - NearPrice.echo u (t-z) x)) (tollEcho t) := by
  obtain ⟨L,R⟩ := abs_le.mp q
  have J := (paid_tag (by norm_num : (0.16:ℝ) ≤ 0.195)).scale
    (show (0:ℝ) ≤ if t < 0.2 then 0 else 0.68 by split <;> norm_num)
  refine J.mono ?_ ?_
  · intro x _
    have E := d.proxy_echo (t := t) (by linarith only [p]) x
    have A := d.proxy_echo (t := t+z) (by linarith only [p,R]) x
    have B := d.proxy_echo (t := t-z) (by linarith only [p,L]) x
    rw [ite_eq_left p,zero_mul,abs_nonpos_iff] at E
    rw [mul_sub,mul_sub,mul_left_comm,E]
    have K := (tag_range 0.16 0.195 x).1
    rw [abs_le] at A B
    split_ifs at A B ⊢ <;> linarith
  unfold tollEcho
  split <;> norm_num

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.Data.gate_pair
#check @NearPrice.Data.echo_pair
#print axioms NearPrice.Data.gate_pair
#print axioms NearPrice.Data.echo_pair
