module

public import Ruler170.NearPaid

/-! La discrepancia entre los perfiles exactos y los dos polinomios, en el mismo intervalo. -/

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


def F (u : Front) (t x : ℝ) := headTerm u x + fall u t x
def G (u : Front) (t x : ℝ) := rise u t x + echo u t x

def deviation (u : Front) (s : Setup) (t x : ℝ) :=
  |F u t x - base s t x| + |G u t x - right s t x|

theorem strip_top (b x : ℝ) : strip b x ≤ 1 := by
  by_cases a : x ∈ Ico b b₀ <;> simp [strip,a]

theorem square_dev {t e z y : ℝ} (p : 0 ≤ e)
    (q : e ≤ 0.000375+30*z+(if t < 0.2 then 0 else 0.12)*y)
    (j : z ∈ Icc (0:ℝ) 2) (k : y ∈ Icc (0:ℝ) 1) :
    e^2 ≤ 0.0000002 + 4000*z + (if t < 0.2 then 0 else 0.015)*y := by
  refine (pow_le_pow_left₀ p q 2).trans ?_
  split <;> linarith only [mul_le_mul_of_nonneg_right j.2 j.1,
    mul_le_mul_of_nonneg_right k.2 k.1,mul_le_mul_of_nonneg_right k.2 j.1,j.1,k.1]

def allowanceSq (t : ℝ) : ℝ := if t < 0.2 then 0.00000022 else 0.001351

variable {u : Front} {s : Setup} {t x : ℝ}

theorem Data.dev (d : Data u s) (h : t ∈ Icc u.b 0.30) :
    Paid (fun x ↦ deviation u s t x ^ 2) (allowanceSq t) := by
  have K := (d.strip_paid 0).add (d.strip_paid t)
  have V := (paid_tag (by norm_num : (0.05:ℝ) ≤ 0.14)).scale
    (show (0:ℝ) ≤ if t < 0.2 then 0 else 0.015 by split <;> norm_num)
  refine (((paid_const 0.0000002).add (K.scale (by norm_num : (0:ℝ) ≤ 4000))).add V).mono ?_ ?_
  · intro x j
    have H : t ∈ Icc (0.105:ℝ) 0.355 :=
      ⟨by linarith only [d.levels.start,h.1],by linarith only [h.2]⟩
    have R := d.rise H j (by
      have L : b₀ ≤ 0.17 := by norm_num [b₀]
      linarith only [j.1,d.levels.start,h.1,L])
    rw [sub_zero]
    apply square_dev (add_nonneg (abs_nonneg _) (abs_nonneg _)) _
      ⟨add_nonneg (strip_nn ..) (strip_nn ..),by linarith only [strip_top u.b x,strip_top u.b (x-t)]⟩
      (tag_range ..)
    unfold F G base
    rw [add_sub_add_comm,show NearPrice.rise u t x+NearPrice.echo u t x-right s t x =
      (NearPrice.rise u t x-right s t x)+NearPrice.echo u t x by ring]
    exact (add_le_add ((abs_add_le ..).trans (add_le_add (d.head j) (d.fall H j)))
      ((abs_add_le ..).trans (add_le_add R (d.echo j h.2)))).trans (by linarith)
  unfold allowanceSq
  split <;> norm_num

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.square_dev
#check @NearPrice.Data.dev
#print axioms NearPrice.square_dev
#print axioms NearPrice.Data.dev
