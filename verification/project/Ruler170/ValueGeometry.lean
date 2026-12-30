module

public import Ruler170.AffineBill
import all Ruler170.TreeCoreLine

/-! Una pérdida espectral libre para cada varianza, con los mismos dos signos bajos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Forms

def LossCap {k : Tilt} (p : Profiles k) (v price : ℝ) :=
  ∀ t, 0.556406*(gain p.T t * deficit v t) ≤ price

variable {k : Tilt} {p : Profiles k} {price : ℝ}

theorem LossCap.nonneg {v : ℝ} (h : LossCap p v price) : 0 ≤ price := by
  simpa [deficit,flat,Spectral.base,span,min_eq_left (show 0 ≤ π/2 by positivity)] using h 0

theorem LossCap.bound (s : Setting) (d : Localization.Core s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) (h : LossCap p s.V price)
    (e : ResidualTests s.b s.h s.p) :
    s.A * loss s.V (distribution (s.components p.T)) ≤ price := by
  apply spectral_loss (s.regular p.T) s.signal_regular (s.signal_energy_core d l e) h.nonneg
  intro t
  have B : s.A*(gain p.T (Spectral.scale t)*deficit s.V (Spectral.scale t)) ≤
      price / 0.8827797 := by
    rw [le_div_iff₀ (by norm_num)]
    have u : s.A ≤ 0.630288 := d.high
    have a : 0 ≤ s.A := s.small.le
    linarith only [mul_le_mul_of_nonneg_left (h (Spectral.scale t)) a,
      mul_le_mul_of_nonneg_right u h.nonneg,h.nonneg]
  rw [Setting.components,s.signal.gain_eq]
  have z : 0 ≤ Spectral.power s.baseSignal t := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right B z]

theorem quadratic_price {P : Plan} (g : P.LowGeometry)
    (s : Setting) (w : Corners s) (A : Axes) (d : Localization.Core s.a s.b s.μ)
    (even : p.Even) (h : LossCap p s.V price) (e : ResidualTests s.b s.h s.p)
    (fit : P.Precision (recipe s w A)) :
    0.041018*s.energy k + p.horizontal A s + 0.25*p.vertical A s - price ≤
      (s.tests_core d k w).quadratic := by
  obtain ⟨l,n⟩ := near_of_arc Enclose.verified_residuals.narrow.toTables.arc s
  have b : 0.16 ≤ s.b := le_trans (by norm_num) n.lower
  have cmp := P.low_comparison (regular s w A) n fit g.directions g.lines
  let F := s.components p.T
  let σ := distribution F
  let u := s.tests_core d k w
  have fin : IsFiniteMeasure σ := finite_distribution (s.regular p.T)
  have waves : u.Wave σ := s.lag_wave p.match_H u rfl
  have samples : Samples σ F := canonical (s.regular p.T) (fun i ↦ (s.valid p.T i).good)
  have m : σ.real univ = s.energy k := waves.mass
  have C : Spectral.charge s.b σ ≤ 0.1582*s.energy k := by
    rw [← m]
    exact samples.charge_of_components fun i ↦ Schur.charge_bound s.b b (F i)
      (s.valid p.T i) (supported p s w A i)
  have low : LowVertices u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*s.energy k)
      (0.041*s.energy k + p.horizontal A s + 0.25*p.vertical A s + 0.00593*s.energy k) := by
    intro r hr
    change u.needed (p.horizontal A s) (p.vertical A s) + 0.00593*s.energy k ≤
      u.trialForm σ 0.6219 r
    rw [add_comm,← le_sub_iff_add_le]
    have sum : (∑ i, P.grid.lower 0.6219 r (F i)) ≤
        u.trialForm σ 0.6219 r - u.needed (p.horizontal A s) (p.vertical A s) := by
      rw [form_sum_core p s w A d even]
      exact Finset.sum_le_sum fun i _ ↦ cmp _ (s.valid p.T i) (supported p s w A i) r hr
    refine le_trans ?_ sum
    rw [← samples.sum.trans m,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (P.low_valid g.signs).form_bound (samples.regular i) r hr
  have t := abs_le.mp (s.shift_cap_core d l)
  have a := apply_low_margin m C (d.var_le.trans (by norm_num)) (s.lo_core d) d.high
    (s.low_beta_core d) (show s.β ≤ 0.0071 by linarith only [t.2]) (h.bound s d l e) low
  rw [u.split_form,waves.front,waves.density]
  refine le_trans ?_ a
  change _ ≤ _ - floorLoss s.V * _ - _
  unfold floorLoss
  split <;> linarith only [s.norm_nonneg k]

end Ruler170.Affine
open Ruler170.Affine
#check @LossCap.bound
#check @quadratic_price
#print axioms LossCap.bound
#print axioms quadratic_price
