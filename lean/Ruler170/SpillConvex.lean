module

public import Ruler170.SpillFixed

/-! Convexidad de la potencia y el precio para ejes arbitrarios. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

def blend {E : Type*} [SMul ℝ E] [Add E] (x : ℝ) (f g : E) := (1-x) • f + x • g

variable {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) {f g : ℝ → ℝ} (u : Signal f) (v : Signal g)

theorem blend_le {a b c : ℝ} (p : a ≤ c) (q : b ≤ c) (z : x ∈ Icc (0:ℝ) 1) :
    (1-x)*a + x*b ≤ c := by
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr z.2),
    mul_le_mul_of_nonneg_left q z.1]

include u v in
theorem blend_dot {r : ℝ → ℝ} (e : Signal r) (y : ℝ) :
    dot r (blend y f g) = (1-y)*dot r f + y*dot r g := by
  rw [blend,dot_add e (scaled _ u) (scaled _ v),dot_mul,dot_mul]

include u v in
theorem blend_away (A : Axes) (y : ℝ) :
    A.away (blend y f g) = blend y (A.away f) (A.away g) := by
  simp only [Axes.away,blend_dot u v A.one,blend_dot u v A.two]
  funext t
  simp only [blend,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

include h in
theorem blend_sq (a b : ℝ) :
    ((1-x)*a+x*b)^2 ≤ (1-x)*a^2+x*b^2 := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h.2) h.1) (sq_nonneg (a-b))]

include h u v in
theorem blend_energy :
    Spectral.weight (blend x f g) ≤ (1-x)*Spectral.weight f + x*Spectral.weight g := by
  have E := plus (scaled (1-x) u) (scaled x v)
  rw [← square,← square,← square]
  simp only [dot,← integral_const_mul]
  rw [← integral_add ((Shares.prod u u).const_mul _) ((Shares.prod v v).const_mul _)]
  apply integral_mono (Shares.prod E E)
    (((Shares.prod u u).const_mul _).add ((Shares.prod v v).const_mul _))
  intro t
  simpa only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_two] using blend_sq h (f t) (g t)

include h u v in
theorem blend_cost (s : Share) (A : Axes) :
    s.cost A (blend x f g) ≤ (1-x)*s.cost A f + x*s.cost A g := by
  have r := s.base
  have t := s.first
  have w := s.second
  simp only [Share.cost,blend_away u v,blend_dot u v A.one,blend_dot u v A.two]
  refine (add_le_add (add_le_add
    (div_le_div_of_nonneg_right (blend_sq h (dot A.u f) (dot A.u g)) (by positivity))
    (div_le_div_of_nonneg_right (blend_sq h (dot A.v f) (dot A.v g)) (by positivity)))
    (div_le_div_of_nonneg_right (blend_energy h (A.signal u) (A.signal v)) (by positivity))).trans_eq ?_
  ring

variable {F G : Signals} (U : Shares.Valid F) (V : Shares.Valid G)

include h U V in
theorem blend_power {c : ℝ} (a : Shares.power F ≤ c) (b : Shares.power G ≤ c) :
    Shares.power (blend x F G) ≤ c := by
  apply le_trans _ (blend_le a b h)
  simp only [Shares.power,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ blend_energy h (U i) (V i)

include h U V in
theorem blend_price (s : Share) (A : Axes) {c : ℝ} (a : s.price A F ≤ c) (b : s.price A G ≤ c) :
    s.price A (blend x F G) ≤ c := by
  apply le_trans _ (blend_le a b h)
  simp only [Share.price,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ blend_cost h (U i) (V i) s A

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @blend_energy
#check @blend_power
#check @blend_price
#print axioms blend_energy
#print axioms blend_power
#print axioms blend_price
