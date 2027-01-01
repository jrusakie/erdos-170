module

public import Ruler170.ExtraResult
import all Ruler170.DriftTransport

/-! La estimación del exceso sólo depende de la factibilidad y la cota de masa.
Se conservan los mismos mayorantes de SpillBudget, SpillCut y ExtraPoint. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine.Spill
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace
open Ruler170.Localization.Drift

structure Capped (μ : Measure ℝ) [IsFiniteMeasure μ] : Prop where
  feasible : SparseRulers.Feasible μ
  cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664

variable {s : Setting}

theorem paid_plain (s : Setting) (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ) :
    read test s.E ≤ 1 := by
  have a := spill_power g.feasible s.b_pos
  rw [Setting.E,(read _).map_smul,smul_eq_mul,evaluate,one_div,inv_mul_eq_div,
    div_le_iff₀ s.a_pos]
  change (∫ t, 538.5 * Harmonic.loss Harmonic.freq t ∂Dual.overflow s.μ s.b) ≤ 1 * Reduction.initial s.μ
  rw [integral_const_mul]
  linarith only [a,g.cut,d.low,Harmonic.bounds.1,Harmonic.power_nonneg s.μ Harmonic.freq]

/-- No se pide una selección medible de los testigos de las tarifas. -/
theorem integrate_plain (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ)
    {f : Test} {a : ℝ} (n : 0 ≤ a)
    (h : ∀ t ∈ Icc s.b 1, -(toll t * a) ≤ f.val t) : -a ≤ read f s.E := by
  have k : read ((-a) • test) s.E ≤ read f s.E := by
    apply excess_mono
    intro t ht
    change -a * toll t ≤ f.val t
    linarith only [h t ht]
  rw [read_smul] at k
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (paid_plain s g d) n]) k

theorem interaction_plain (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ) (w : Corners s)
    {k : Tilt} {t a : ℝ} (h : Interaction (front s w) k t a) :
    let u := s.tests_core_five d k w;
    -a ≤ (slice s.E u.g).val t - 1/2*(right s.E u.W).val t := by
  let u := s.tests_core_five d k w
  have b : -a ≤ read (shift t u.g - (1/2:ℝ) • mirrorAt t u.W) s.E := by
    apply integrate_plain g d h.1
    intro x hx
    have H := h.2 x hx
    change 1/2*(mean k.K w.W).val (t-x) +
      ((lowerPhi s k).val (x-t) - s.β * (mean k.K w.Y).val (x-t)) ≤ _ at H
    rw [sub_val,scale_val,mirrorAt_apply]
    change _ ≤ (mean k.H s.sourceTest).val (x-t) + s.β * (mean k.K w.Y).val (x-t) -
      1/2*(mean k.K w.W).val (t-x)
    linarith only [H,(Shares.phi s k (x-t)).1]
  rw [read_sub,read_smul,left_read,right_read] at b
  exact b

theorem estimate_plain {k : Tilt} {c : Test} (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ)
    (w : Corners s) (p : Profiles k) (h : p.Even) {t a : ℝ}
    (ha : Interaction (front s w) k t a) (hc : Allowed s.b k c) :
    floorAt (front s w) k t a c + pairing (s.components p.T) (curve (front s w) p t c) ≤
      (s.tests_core_five d k w).excessTest.val t + tariff t * Shares.power (s.components p.T) := by
  let u := s.tests_core_five d k w
  have A : -(s.γ * mixedLoss w k t) ≤ (right s.G u.g).val t - (right s.G u.W).val t :=
    mixed_mass_core_five w k t d
  have B : -a ≤ (slice s.E u.g).val t - 1/2*(right s.E u.W).val t := interaction_plain g d w ha
  have D : pairing (s.components p.T) (p.contour s (excessLeft w t) (excessRight t s)) =
      termsExcess t u := p.excess_linear_core_five w d t
  have E := cut_pair (s := s) p (excessLeft w t) (excessRight t s) hc
  rw [D] at E
  change Shares.first s u.W u.Y t - s.γ*mixedLoss w k t - a -
    read (mean k.K c) (s.H+s.β • s.P) +
    pairing (s.components p.T) (p.contour s (excessLeft w t - c) (excessRight t s)) ≤
    u.excessTest.val t + _
  rw [split_excess]
  unfold u at *
  linarith only [A,B,E,lag p s h d w t]


namespace Extra
variable {k : Tilt}

theorem enough_plain (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ)
    (w : Corners s) (p : Profiles k) (h : p.Even) (A : Axes)
    (checks : ∀ t ∈ Icc s.b 1, Admissible (front s w) p A t) :
    0 ≤ (s.tests_core_five d k w).E + share.joint A (s.components p.T) := by
  let F := s.components p.T
  let u := s.tests_core_five d k w
  have nonneg : 0 ≤ share.joint A F := add_nonneg
    (add_nonneg (mul_nonneg share.base.le (power_pos F))
      (mul_nonneg share.first (projection_pos _ _)))
    (mul_nonneg share.second (projection_pos _ _))
  have e : -share.joint A F ≤ read u.excessTest s.E := by
    apply integrate_plain g d nonneg
    intro t ht
    obtain ⟨a,c,r,hr,ha,hc,cap,price⟩ := checks t ht
    have H : 0 < toll t := lt_of_lt_of_le (by norm_num)
      (toll_lower ⟨(support_start s).trans ht.1,ht.2⟩)
    have V : Valid (curve (front s w) p t c) :=
      p.valid s (excessLeft w t - c) (excessRight t s)
    exact single A (s.valid _) V H hr cap price (estimate_plain g d w p h ha hc)
  rw [u.excess_read] at e
  exact neg_le_iff_add_nonneg.mp e


#check @enough_plain
#print axioms enough_plain
end Extra
end Ruler170.Affine.Spill
