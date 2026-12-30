module

public import Ruler170.SpillCut
import all Ruler170.DriftTransport

/-! Pago de la integral de exceso sin las dos ventanas lejanas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

def charge (r : ℝ) (hr : 0 < r) : Share :=
  ⟨r,0.3,0.05,hr,by norm_num,by norm_num⟩

def full : Share := charge 0.01001 (by norm_num)

/-- Cada punto gasta sólo su propia fracción del presupuesto. -/
theorem pointwise (A : Axes) {F L : Signals} (hF : Valid F) (hL : Valid L)
    {w z r n v : ℝ} (hw : 0 < w) (hr : 0 < r) (cap : w*r + z ≤ w*0.01001)
    (price : (charge r hr).price A L ≤ w*n)
    (bound : n + pairing F L ≤ v + z*Shares.power F) :
    -(w * full.joint A F) ≤ v := by
  let R := charge r hr
  have E := mul_nonneg (sq_nonneg w) (R.sum A hF hL (1/w))
  have J : w^2*(R.joint A F + 1/w*pairing F L + (1/w)^2*R.price A L) =
      w^2*R.joint A F + w*pairing F L + R.price A L := by field_simp
  rw [J] at E
  have P : R.price A L ≤ w*n := price
  have q : 0 ≤ w*R.joint A F + pairing F L + n := by
    apply nonneg_of_mul_nonneg_right _ hw
    linarith only [E,P]
  have B := mul_le_mul_of_nonneg_right cap (Shares.power_pos F)
  unfold R at q
  dsimp only [Share.joint,full,charge] at q ⊢
  linarith only [q,B,bound]

variable {k : Tilt} {s : Setting} {C : ℝ}

def Point (u : Front) (p : Profiles k) (A : Axes) (t : ℝ) : Prop :=
  ∃ (a : ℝ) (c : Test) (r : ℝ) (hr : 0 < r),
    Interaction u k t a ∧ Allowed u.b k c ∧
    toll t*r + tariff t ≤ toll t*0.01001 ∧
    (charge r hr).price A (curve u p t c) ≤ toll t * floorAt u k t a c

theorem sufficient (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ)
    (w : Corners s) (p : Profiles k) (h : p.Even) (A : Axes)
    (checks : ∀ t ∈ Icc s.b 1, Point (front s w) p A t) :
    0 ≤ (s.tests_core_five d k w).E + full.joint A (s.components p.T) := by
  let F := s.components p.T
  let u := s.tests_core_five d k w
  have nonneg : 0 ≤ full.joint A F := add_nonneg
    (add_nonneg (mul_nonneg full.base.le (power_pos F))
      (mul_nonneg full.first (projection_pos _ _)))
    (mul_nonneg full.second (projection_pos _ _))
  have e : -full.joint A F ≤ read u.excessTest s.E := by
    apply integrate g d nonneg
    intro t ht
    obtain ⟨a,c,r,hr,ha,hc,cap,price⟩ := checks t ht
    have H : 0 < toll t := lt_of_lt_of_le (by norm_num)
      (toll_lower ⟨(support_start s).trans ht.1,ht.2⟩)
    have V : Valid (curve (front s w) p t c) :=
      p.valid s (excessLeft w t - c) (excessRight t s)
    exact pointwise A (s.valid _) V H hr cap price (local_estimate g d w p h ha hc)
  rw [u.excess_read] at e
  exact neg_le_iff_add_nonneg.mp e

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @pointwise
#check @sufficient
#print axioms pointwise
#print axioms sufficient
