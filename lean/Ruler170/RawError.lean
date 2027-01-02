module

public import Ruler170.RawIdentity

/-! Error uniforme salvo las dos copias del intervalo entre los nudos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def strip (b x : ℝ) := (Ico b b₀).indicator (fun _ ↦ (1:ℝ)) x

theorem strip_nn (b x : ℝ) : 0 ≤ strip b x := indicator_nonneg (fun _ _ ↦ zero_le_one) _

def box := Icc (0.1:ℝ) 1.055

structure Pair (u : Front) (f g : ℝ → ℝ) : Prop where
  knot : u.b ≤ b₀
  narrow : b₀-u.b ≤ 1e-30
  first : ∀ x ∈ Icc (-0.061:ℝ) 1.055, |φ u x - f x| ≤ 0.00017 ∧ |f x| ≤ 3
  second : ∀ x ∈ Icc (0.1:ℝ) 1.216, |χ u x - g x| ≤ 0.00017 + strip u.b x ∧ |g x| ≤ 2

variable {u : Front} {f g : ℝ → ℝ} {q t x : ℝ}

theorem Pair.within (c : Pair u f g) (p : Gap.Ends u)
    (ht : t ∈ Ioo (0:ℝ) u.b) (hq : |exp (-2*t)-q| ≤ 0.00002)
    (h : x ∈ Icc (u.b-0.055) (1+0.055)) :
    |raw u t x - move f g q t x| ≤ 0.0008 + strip u.b x + strip u.b (x+t) := by
  have B : b₀ ≤ 0.1602 := by norm_num [b₀]
  have L := c.first x ⟨by linarith only [p.start,h.1],by linarith only [h.2]⟩
  have R := c.second x ⟨by linarith only [p.start,h.1],by linarith only [h.2]⟩
  have U := c.first (x-t) ⟨by linarith only [h.1,ht.2],by linarith only [h.2,ht.1]⟩
  have V := c.second (x+t) ⟨by linarith only [p.start,h.1,ht.1],
    by linarith only [h.2,ht.2,c.knot,B]⟩
  have a : |exp (-2*t)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith only [ht.1]
  have mul {x y k r : ℝ} (m : |x-y| ≤ k) (v : |y| ≤ r) :
      |exp (-2*t)*x - q*y| ≤ k+0.00002*r := by
    rw [show exp (-2*t)*x - q*y = exp (-2*t)*(x-y)+(exp (-2*t)-q)*y by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) a).trans m
    rw [abs_mul]
    exact mul_le_mul hq v (abs_nonneg _) (by norm_num)
  rw [identity u ht.1.le h,move,move,abs_le]
  constructor <;> linarith only [abs_le.mp L.1, abs_le.mp R.1, abs_le.mp (mul U.1 U.2),
    abs_le.mp (mul V.1 V.2)]

theorem square_error {a b d x y : ℝ} (p : |a-b| ≤ 0.0008 + strip d x + strip d y) :
    a^2 ≤ 1.1*b^2 + 0.00000704 + 33*(strip d x + strip d y) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) p 2
  rw [sq_abs] at h
  have k := sq_nonneg (b - 10*(a-b))
  unfold strip at *
  simp only [indicator] at *
  split_ifs at * <;> linarith only [h,k]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Pair.within
#check @RawPrice.square_error
#print axioms RawPrice.Pair.within
#print axioms RawPrice.square_error
