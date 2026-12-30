module

public import Ruler170.GapPolynomial

/-! Tres saltos y cinco cotas polinómicas en intervalos cerrados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

namespace Curve

def Cap (p : List ℤ) (h c : ℝ) := ∀ x ∈ Icc (0:ℝ) h, |pol p x| ≤ c

theorem bend {p n : List ℤ} (a : Cap p.tail.tail 0.16 10)
    (b : Cap n.tail.tail 0.16 10) (w : -0.0066 ≤ pol p.tail 0 + pol n.tail 0) :
    Bend (across p n) 0.000001 := by
  apply bend_of_speed (across_cont _ _) (across_link _ _)
  have E : -slopeAt p n = splice 0 (fun x ↦ pol n.tail (-x)) (-pol p.tail) := by
    funext x
    simp only [slopeAt,splice,Pi.neg_apply]
    split <;> simp
  rw [E]
  apply splice_speed (by norm_num)
  · apply oneSided_of_deriv ((poly_cont n.tail).comp continuous_neg)
    intro x hx
    refine ⟨_,back n.tail x,?_⟩
    linarith only [(abs_le.mp (b (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩)).1]
  · apply oneSided_of_deriv (poly_cont p.tail).neg
    intro x hx
    exact ⟨_,(diff p.tail x).neg,by linarith only [(abs_le.mp (a x hx)).1]⟩
  simp only [Pi.neg_apply,neg_zero]
  linarith only [w]

theorem speed {p n : List ℤ} (a : Cap p.tail.tail.tail 0.271 20)
    (b : Cap n.tail.tail.tail 0.16 20)
    (w : pol p.tail.tail 0 - pol n.tail.tail 0 ≤ 0.07) :
    Speed (second p n) 0.271 20 0.07 := by
  apply splice_speed (by norm_num)
  · apply oneSided_of_deriv ((poly_cont n.tail.tail).comp continuous_neg)
    intro x hx
    refine ⟨_,back n.tail.tail x,?_⟩
    linarith only [(abs_le.mp (b (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩)).1]
  · apply oneSided_of_deriv (poly_cont p.tail.tail)
    exact fun x hx ↦ ⟨_,diff _ x,(abs_le.mp (a x hx)).2⟩
  simpa only [neg_zero] using w

theorem extra_speed {p : List ℤ} (a : Cap p.tail 0.111 12) (w : pol p 0 ≤ 0.79) :
    Speed (extra p) 0.271 12 0.79 := by
  apply splice_speed (by norm_num)
  · intro x y _ b _
    linarith only [b]
  · apply oneSided_of_deriv ((poly_cont p).comp (continuous_id'.sub continuous_const))
    intro x hx
    have D := (diff p (x-b₀)).comp x ((hasDerivAt_id' x).sub_const b₀)
    rw [mul_one] at D
    refine ⟨_,D,(abs_le.mp (a (x-b₀) ⟨sub_nonneg.mpr hx.1,?_⟩)).2⟩
    linarith only [hx.2,show 0.16 < b₀ by norm_num [b₀]]
  simpa only [sub_self,sub_zero] using w

structure Piece where
  d : List ℤ
  r : List ℤ
  n : List ℤ
  h : List ℤ

def Piece.law (P : Piece) := across P.d P.n
def Piece.move (P : Piece) := across P.r P.n + extra P.h

structure Shape (P : Piece) : Prop where
  dc : Cap P.d.tail.tail 0.16 10
  nc : Cap P.n.tail.tail 0.16 10
  rc : Cap P.r.tail.tail.tail 0.271 20
  nc' : Cap P.n.tail.tail.tail 0.16 20
  hc : Cap P.h.tail.tail.tail 0.111 12
  dj : -0.0066 ≤ pol P.d.tail 0 + pol P.n.tail 0
  matchR : pol P.r.tail 0 + pol P.n.tail 0 = 0
  matchH : pol P.h 0 = 0
  smoothH : pol P.h.tail 0 = 0
  rj : pol P.r.tail.tail 0 - pol P.n.tail.tail 0 ≤ 0.07
  hj : pol P.h.tail.tail 0 ≤ 0.79
  drop : ∀ t ∈ Icc 0 b₀,
    3.42*t^2-0.0007*t-0.0000005 ≤ pol P.r 0 - pol P.r t

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.bend
#check @Gap.Curve.speed
#check @Gap.Curve.extra_speed
#print axioms Gap.Curve.bend
#print axioms Gap.Curve.speed
#print axioms Gap.Curve.extra_speed
