module

public import Ruler170.SmoothSize

/-! El producto de dos tiendas del mismo salto es no negativo aunque la pendiente sea negativa. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def ramps (b w r c a e z : ℝ) :=
  wave b w r a e (tent 0 z) - wave b w c a e (tent 0 z)

def motion (b w t c a e z : ℝ) :=
  ramps b w c (c+t) a 0 z + ramps b w (c-t) c 0 e z

theorem toll (b w r c a e : ℝ) {z v : ℝ} (h : |z| ≤ 0.055) (p : 0 ≤ v)
    (H : (1.025*(a^2 / Borel.weight b r + e^2*Borel.weight b r)+2*a*e +
          (1.025*(a^2 / Borel.weight b c + e^2*Borel.weight b c)+2*a*e)) * (2/3) ≤ v^2) :
    Size (ramps b w r c a e z) (v*|z| * √|z|) := by
  have E := tent_narrow h
  refine Size.distance (E.wave_ok _ _ _ _ _) (E.wave_ok _ _ _ _ _) ?_ (by positivity) ?_
  · intro x
    simp only [wave]
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (Wide.Kink.nonneg ..) (Wide.Kink.nonneg ..))
  apply (add_le_add (E.wave_bound _ _ _ _ _) (E.wave_bound _ _ _ _ _)).trans
  rw [← add_mul,tent_weight,← mul_assoc,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  exact (mul_le_mul_of_nonneg_right H (pow_nonneg (abs_nonneg z) 3)).trans_eq (by ring)

theorem motion_size (b w : ℝ) {t c a e z v q : ℝ}
    (h : |z| ≤ 0.055) (t0 : 0 ≤ t) (p : 0 ≤ v) (s : 0 ≤ q)
    (L : 4.1*a^2 ≤ 3*v^2*Borel.weight b c)
    (R : 4.1*e^2*Borel.weight b c ≤ 3*q^2) :
    Size (motion b w t c a e z) ((v+q)*|z| * √|z|) := by
  have A := weight_pos b c
  have left : 4.1*(a^2/Borel.weight b c) ≤ 3*v^2 := by
    rw [← mul_div_assoc,div_le_iff₀ A]
    exact L
  have B := div_le_div_of_nonneg_left (sq_nonneg a) A (weight_mono b
    (le_add_of_nonneg_right t0 : c ≤ c+t))
  have C := mul_le_mul_of_nonneg_left (weight_mono b (sub_le_self c t0)) (sq_nonneg e)
  unfold motion
  rw [add_mul,add_mul]
  refine (toll b w c (c+t) a 0 h p ?_).add (toll b w (c-t) c 0 e h s ?_)
  · simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    linarith only [left,B]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,mul_zero,zero_mul,add_zero]
  linarith only [R,C]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.toll
#check @Smooth.motion_size
#print axioms Smooth.toll
#print axioms Smooth.motion_size
