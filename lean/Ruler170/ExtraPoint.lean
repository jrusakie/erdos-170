module

public import Ruler170.ExtraBill
import all Ruler170.DriftTransport

/-! Pago del exceso con la proyección horizontal completa que deja el hueco. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

def rate (r : ℝ) (hr : 0 < r) : Share :=
  ⟨r,0.5,0.05,hr,by norm_num,by norm_num⟩

def share : Share := rate 0.012 (by norm_num)

/-- Cada punto gasta sólo su propia fracción del presupuesto. -/
theorem single (A : Axes) {F L : Signals} (hF : Valid F) (hL : Valid L)
    {w z r n v : ℝ} (hw : 0 < w) (hr : 0 < r) (cap : w*r + z ≤ w*0.012)
    (price : (rate r hr).price A L ≤ w*n)
    (bound : n + pairing F L ≤ v + z*Shares.power F) :
    -(w * share.joint A F) ≤ v := by
  let R := rate r hr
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
  dsimp only [Share.joint,share,rate] at q ⊢
  linarith only [q,B,bound]

variable {k : Tilt} {s : Setting} {C : ℝ}

def Admissible (u : Front) (p : Profiles k) (A : Axes) (t : ℝ) : Prop :=
  ∃ (a : ℝ) (c : Test) (r : ℝ) (hr : 0 < r),
    Interaction u k t a ∧ Allowed u.b k c ∧
    toll t*r + tariff t ≤ toll t*0.012 ∧
    (rate r hr).price A (curve u p t c) ≤ toll t * floorAt u k t a c

theorem enough (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ)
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
    apply integrate g d nonneg
    intro t ht
    obtain ⟨a,c,r,hr,ha,hc,cap,price⟩ := checks t ht
    have H : 0 < toll t := lt_of_lt_of_le (by norm_num)
      (toll_lower ⟨(support_start s).trans ht.1,ht.2⟩)
    have V : Valid (curve (front s w) p t c) :=
      p.valid s (excessLeft w t - c) (excessRight t s)
    exact single A (s.valid _) V H hr cap price (local_estimate g d w p h ha hc)
  rw [u.excess_read] at e
  exact neg_le_iff_add_nonneg.mp e

theorem reuse {u : Front} {p : Profiles k} {A : Axes} {t : ℝ} (pos : 0 < toll t)
    (e : Point u p A t) : Admissible u p A t := by
  obtain ⟨a,c,r,hr,i,j,l,m⟩ := e
  refine ⟨a,c,r,hr,i,j,by linarith only [pos,l],le_trans ?_ m⟩
  apply Finset.sum_le_sum
  intro n _
  dsimp only [Share.cost,rate,charge]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (by linarith)) le_rfl) le_rfl

end Extra

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Extra.single
#check @Extra.enough
#check @Extra.reuse
#print axioms Extra.single
#print axioms Extra.enough
#print axioms Extra.reuse
