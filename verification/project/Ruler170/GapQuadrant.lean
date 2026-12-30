module

public import Ruler170.GapNegative

/-! Coste del cruce de b a partir de dos momentos sin cotas de cola. -/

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

/-- Sólo cuenta el cuadrante en que ambos desplazamientos son negativos. -/
structure CrossCap (t a c : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ c
  cover : ∀ s ∈ Icc (-0.11:ℝ) 0.11, ∀ z ∈ Ioo (-(1/20:ℝ)) (1/20),
    0.16019 ≤ t-z-s → 1 ≤ (a+c*negSquare z)*negSquare s

theorem CrossCap.first {t r c : ℝ} (e : t ≤ r) (u : r < 0.05019)
    (n : 0 ≤ c) (h : 1 ≤ c*(0.11*(0.05019-r))^2) : CrossCap t 0 c := by
  refine ⟨le_rfl,n,?_⟩
  intro s hs z hz d
  have a : s ≤ 0 := by linarith only [e,u,hz.1,d]
  have b : z ≤ 0 := by linarith only [e,u,hs.1,d]
  have m : 0.11*(0.05019-r) ≤ z*s := by
    have q := mul_nonneg (show 0 ≤ s+0.11 by linarith only [hs.1])
      (show 0 ≤ z+0.11 by linarith only [hz.1])
    linarith only [q,d,e]
  rw [zero_add,negSquare,negSquare,min_eq_left a,min_eq_left b,mul_assoc,← mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (sub_nonneg.mpr u.le)) m 2) n)

theorem CrossCap.last {t : ℝ} (h : t ≤ 0.05) : CrossCap t 100 1000000 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro s hs z hz d
  have a : s ≤ 0 := by linarith only [h,hz.1,d]
  have b : z ≤ 0 := by linarith only [h,hs.1,d]
  rw [negSquare,negSquare,min_eq_left a,min_eq_left b,add_mul,mul_assoc,← mul_pow]
  rcases le_total (-s) 0.1 with k|k
  · have m : 0.001 ≤ z*s := by
      have q := mul_nonneg (show 0 ≤ s+0.1 by linarith only [k])
        (show 0 ≤ z+0.1 by linarith only [hz.1])
      linarith only [q,d,h]
    linarith only [pow_le_pow_left₀ (by norm_num) m 2,sq_nonneg s]
  have q := pow_le_pow_left₀ (by norm_num) k 2
  rw [neg_sq] at q
  linarith only [q,sq_nonneg (z*s)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.CrossCap.first
#check @Gap.CrossCap.last
#print axioms Gap.CrossCap.first
#print axioms Gap.CrossCap.last
