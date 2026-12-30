module

public import Ruler170.GapPolynomialSpeed

/-! La misma aproximación paga el tramo corto y todo el tramo hasta el nudo fijo. -/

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

def Long (f : ℝ → ℝ) (e : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) b₀, ∀ s ∈ Icc (-0.11:ℝ) 0.11,
    2*(3.42*t^2-0.0007*t) - e - (32*t+0.86)*s^2 ≤
      f s - f (s+t) + (f (-s) - f (-s+t))

namespace Curve
variable {P : Piece}

def Piece.d1 (P : Piece) := slopeAt P.r P.n + extra P.h.tail
def Piece.d2 (P : Piece) := second P.r P.n + extra P.h.tail.tail

theorem Shape.step (w : Shape P) {t h L J : ℝ} (u : Speed P.d2 h L J)
    (ht : t ∈ Ioc 0 b₀) (h' : 0.11+t ≤ h) {s : ℝ} (hs : s ∈ Icc (-0.11:ℝ) 0.11) :
    2*(3.42*t^2-0.0007*t) - 0.000001 - (L*t+J)*s^2 ≤
      P.move s - P.move (s+t) + (P.move (-s) - P.move (-s+t)) := by
  have a : Continuous P.move := (across_cont _ _).add (extra_cont w.matchH)
  have b : Continuous P.d1 := (slope_cont w.matchR).add (extra_cont w.smoothH)
  have c : Link P.move P.d1 :=
    fun x i j ↦ (across_link _ _ x i j).add (extra_link _ x i j)
  have d : Link P.d1 P.d2 :=
    fun x i j ↦ (slope_link _ _ x i j).add (extra_link _ x i j)
  have e : P.move 0 - P.move t = pol P.r 0 - pol P.r t := by
    rw [Piece.move,Pi.add_apply,Pi.add_apply,extra_zero w.matchH ht.2,
      extra_zero w.matchH (ht.1.le.trans ht.2),across,splice,splice,
      ite_eq_left ht.1.le,ite_eq_left le_rfl,add_zero,add_zero]
  have z := differenced a b c d u ht.1 h' hs
  rw [e] at z
  linarith only [w.drop t ⟨ht.1.le,ht.2⟩,z]

theorem Shape.long (w : Shape P) : Long P.move 0.000001 := by
  intro t ht s hs
  refine w.step (h := 0.271) ?_ ht ?_ hs
  · intro x y a b c
    simp only [Piece.d2,Pi.add_apply]
    linarith only [speed w.rc w.nc' w.rj x y a b c, extra_speed w.hc w.hj x y a b c]
  · linarith only [ht.2,show b₀ ≤ 0.161 by norm_num [b₀]]

theorem Shape.short (w : Shape P) : Descent P.move 0.000001 := by
  intro t ht s hs
  have b : 0.16 < b₀ := by norm_num [b₀]
  have u : Speed P.d2 0.16 25 0.07 := by
    intro x y a j c
    simp only [Piece.d2,Pi.add_apply]
    have H : ∀ z ≤ (0.16:ℝ), extra P.h.tail.tail z = 0 :=
      fun z hz ↦ ite_eq_right (hz.trans_lt b).not_ge
    rw [H _ c,H _ (j.trans c)]
    linarith only [j,speed w.rc w.nc' w.rj x y a j (by linarith only [c])]
  have h := w.step u ⟨ht.1,by linarith only [ht.2,b]⟩ (by linarith only [ht.2]) hs
  linarith only [h,sq_nonneg t]

theorem Shape.bend (w : Shape P) : Bend P.law 0.000001 :=
  Curve.bend w.dc w.nc w.dj

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.Shape.bend
#check @Gap.Curve.Shape.short
#check @Gap.Curve.Shape.long
#print axioms Gap.Curve.Shape.bend
#print axioms Gap.Curve.Shape.short
#print axioms Gap.Curve.Shape.long
