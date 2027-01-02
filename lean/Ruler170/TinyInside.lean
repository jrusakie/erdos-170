module

public import Ruler170.TinySlack

/-! Suelo ponderado de la transformada del cuadrado en la franja compacta. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

theorem floor_grid {x : ℝ} (l : 0 ≤ x) (h : x ≤ 110) :
    1 ≤ 1500*((40+x^2)*realGrid series ((x/110)^2)) := by
  let t := (x/110)^2
  have K : 0 ≤ eval slack t := by
    refine slack_pos ?_
    have a : x/110 ≤ 1 := by linarith
    have H := pow_le_one₀ (by positivity : 0 ≤ x/110) a (n:=2)
    norm_num [End.point]
    exact ⟨sq_nonneg _,H⟩
  have Y := ((rep_C t 1500).times (((rep_C t 40).plus ((rep_C t 12100).times
    (rep_X t))).times (rep t series))).minus (rep_C t grid64)
  rw [← Y.eq (rep t slack) slack_ok] at K
  push_cast at K
  rw [realGrid,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ grid_pos]
  unfold t at *
  linarith only [K]

theorem square_tone (x : ℝ) :
    tone squareQ.tab 0 0 x = 2*(π*squareQ.image x) := by
  simp only [tone,Sheet.image,cosine,mul_div_cancel₀ _ pi_ne_zero,pow_zero,mul_one,trig,ite_true]
  rfl

theorem square_inside {x : ℝ} (l : 0 ≤ x) (h : x ≤ 110) :
    0.0001 ≤ (40+x^2)*squareQ.image x := by
  have K := floor_grid l h
  have A : x/110 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have D : 0 < (squareQ.tab.d:ℝ) := squareQ_sound.dpos
  have H := grid_precision D square_mod (by decide) series_ok A
  rw [Nat.cast_ofNat,show 110*(x/110)=x by ring,pow_zero,one_mul,square_tone] at H
  have B := mul_le_mul_of_nonneg_left (abs_le.mp H).1 (show 0 ≤ 40+x^2 by positivity)
  have U := pow_le_pow_left₀ l h 2
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [B,K,U,Real.pi_lt_d2]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.floor_grid
#check @Ruler170.FinitePoly.Tiny.square_inside
#print axioms Ruler170.FinitePoly.Tiny.floor_grid
#print axioms Ruler170.FinitePoly.Tiny.square_inside
