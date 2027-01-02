module

public import Ruler170.TapFactors

/-! Certificación conjunta de amplificación, error de los nodos y redondeo con signo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def nearest (x d : ℤ) := (2*x+d)/(2*d)

theorem nearest_cost (x : ℤ) {d : ℤ} (p : (0:ℝ) < d) :
    |(x:ℝ)/d - nearest x d| ≤ 0.5 := by
  have P : 0 < 2*d := by exact_mod_cast (show (0:ℝ) < 2*d by positivity)
  have L := Int.emod_nonneg (2*x+d) P.ne'
  have U := Int.emod_lt_of_pos (2*x+d) P
  have R := Int.emod_add_mul_ediv (2*x+d) (2*d)
  have E : -d ≤ 2*x-2*d*nearest x d ∧ 2*x-2*d*nearest x d ≤ d := by
    unfold nearest
    constructor <;> linarith only [L,U,R]
  have F : -(d:ℝ) ≤ 2*x-2*d*(nearest x d:ℝ) ∧ 2*x-2*d*(nearest x d:ℝ) ≤ d := by
    exact_mod_cast E
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ p]
    linarith only [F.1]
  rw [sub_le_iff_le_add,div_le_iff₀ p]
  linarith only [F.2]

variable {V Y : ℤ} {v y : ℝ}

theorem Amplifies.close (a : Amplifies V v) : |(V:ℝ)/scale - v| ≤ 0.000001 := by
  rw [div_sub' scale_pos.ne',abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos]
  exact a.trans (by norm_num [scale])

theorem Amplifies.round (a : Amplifies V v) : |v - nearest V scale| ≤ 0.51 := by
  have U : |v - (V:ℝ)/scale| ≤ 0.000001 := by rw [abs_sub_comm]; exact a.close
  exact (abs_sub_le _ ((V:ℝ)/scale) _).trans
    ((add_le_add U (nearest_cost V scale_pos)).trans (by norm_num))

def times (V Y : ℤ) := nearest (V*Y) (scale^2)

theorem Amplifies.product (a : Amplifies V v) (b : |v| ≤ 2^40)
    (e : |(Y:ℝ) - scale*y| ≤ 2000000) (g : |y| ≤ 32) :
    |v*y - (V*Y:ℤ)/(scale^2:ℤ)| ≤ 0.0001 := by
  have E : |(Y:ℝ)/scale - y| ≤ 2e-20 := by
    rw [div_sub' scale_pos.ne',abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos]
    exact e.trans (by norm_num [scale])
  have K : |(V:ℝ)/scale| ≤ 2^40+1 := by
    have H := (abs_sub_abs_le_abs_sub _ _).trans a.close
    linarith only [b,H]
  have L := mul_le_mul a.close g (abs_nonneg _) (by norm_num)
  have R := mul_le_mul K E (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at L R
  rw [Int.cast_mul,Int.cast_pow,show (V:ℝ)*Y/(scale:ℝ)^2 =
    ((V:ℝ)/scale - v)*y + (V:ℝ)/scale*((Y:ℝ)/scale-y) + v*y by ring,abs_le]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp R]

theorem Amplifies.entry (a : Amplifies V v) (b : |v| ≤ 2^40)
    (e : |(Y:ℝ) - scale*y| ≤ 2000000) (g : |y| ≤ 32)
    {w : ℝ} (h : |w - v*y| ≤ 0.005) : |w - times V Y| ≤ 0.51 := by
  have p := a.product b e g
  have q := nearest_cost (V*Y) (d := scale^2) (by rw [Int.cast_pow]; exact pow_pos scale_pos _)
  rw [times,abs_le]
  constructor <;> linarith only [abs_le.mp p,abs_le.mp q,abs_le.mp h]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.nearest_cost
#check @Cubic.Amplifies.round
#check @Cubic.Amplifies.entry
#print axioms Cubic.nearest_cost
#print axioms Cubic.Amplifies.round
#print axioms Cubic.Amplifies.entry
