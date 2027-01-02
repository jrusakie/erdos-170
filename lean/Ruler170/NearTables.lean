module

public import Ruler170.NearLowPanel0
public import Ruler170.NearLowPanel1
public import Ruler170.NearLowPanel2
public import Ruler170.NearLowPanel3
public import Ruler170.NearLowPanel4
public import Ruler170.NearLowPanel5
public import Ruler170.NearLowPanel6
public import Ruler170.NearLowPanel7
public import Ruler170.NearLowPanel8
public import Ruler170.NearLowPanel9
public import Ruler170.NearLowPanel10
public import Ruler170.NearHighPanel0
public import Ruler170.NearHighPanel1
public import Ruler170.NearHighPanel2
public import Ruler170.NearHighPanel3
public import Ruler170.NearHighPanel4
public import Ruler170.NearHighPanel5
public import Ruler170.NearHighPanel6
public import Ruler170.NearHighPanel7
public import Ruler170.NearHighPanel8
public import Ruler170.NearHighPanel9
public import Ruler170.NearHighPanel10

/-! Las tres integrales sobre el intervalo completo de sus argumentos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def tariff (t : ℝ) : ℝ := if t < 0.2 then 0.135 else 0.282

structure Tables (s : Setup) : Prop where
  residual : ∀ t ∈ Icc (0.16019:ℝ) 0.30,
    IntegrableOn (fun x ↦ density s t x .norm) window ∧ areaAt s .norm t ≤ tariff t
  parts : ∀ t ∈ Icc (0.16019:ℝ) 0.30,
    IntegrableOn (fun x ↦ density s t x .both) window ∧ areaAt s .both t ≤ 1.8
  projection : ∀ t ∈ Icc (0.105:ℝ) 0.355,
    IntegrableOn (fun x ↦ density s t x .axis) window ∧
    |areaAt s .axis t - fit s.high t| ≤ 0.0012

theorem tables_of_segments {s : Setup} {l a b c r : ℕ}
    (hl : site l = 0.105) (ha : site a = 0.16019)
    (hb : site b = 0.2) (hc : site c = 0.30) (hr : site r = 0.355)
    (p : AtMost s .norm 135 a b) (q : AtMost s .norm 282 b c)
    (w : AtMost s .both 1800 a c) (u : LineFit s l r) : Tables s := by
  constructor
  · intro t h
    rcases lt_or_ge t 0.2 with m|m
    · obtain ⟨j,f⟩ := p t (by rw [ha,hb]; exact ⟨h.1,m.le⟩)
      rw [tariff,ite_eq_left m]
      exact ⟨j,f.trans (by norm_num)⟩
    obtain ⟨j,f⟩ := q t (by rw [hb,hc]; exact ⟨m,h.2⟩)
    rw [tariff,ite_eq_right m.not_gt]
    exact ⟨j,f.trans (by norm_num)⟩
  · intro t h
    obtain ⟨j,f⟩ := w t (by rwa [ha,hc])
    exact ⟨j,f.trans (by norm_num)⟩
  exact fun t h ↦ u t (by rwa [hl,hr])

theorem low_tables : Tables lowSetup := by
  apply tables_of_segments (l := Low0.lo) (a := Low3.lo)
    (b := Low5.lo) (c := Low8.hi) (r := Low10.hi)
  · norm_num [Low0.lo,site,RawPrice.twice,B]
  · norm_num [Low3.lo,site,RawPrice.twice,B]
  · norm_num [Low5.lo,site,RawPrice.twice,B]
  · norm_num [Low8.hi,site,RawPrice.twice,B]
  · norm_num [Low10.hi,site,RawPrice.twice,B]
  · exact (AtMost.join Low3.NORM.verified
    Low4.NORM.verified)
  · exact (AtMost.join (AtMost.join (AtMost.join Low5.NORM.verified
    Low6.NORM.verified)
    Low7.NORM.verified)
    Low8.NORM.verified)
  · exact (AtMost.join (AtMost.join (AtMost.join (AtMost.join (AtMost.join Low3.BOTH.verified
    Low4.BOTH.verified)
    Low5.BOTH.verified)
    Low6.BOTH.verified)
    Low7.BOTH.verified)
    Low8.BOTH.verified)
  exact (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join Low0.AXIS.verified
    Low1.AXIS.verified)
    Low2.AXIS.verified)
    Low3.AXIS.verified)
    Low4.AXIS.verified)
    Low5.AXIS.verified)
    Low6.AXIS.verified)
    Low7.AXIS.verified)
    Low8.AXIS.verified)
    Low9.AXIS.verified)
    Low10.AXIS.verified)

theorem high_tables : Tables highSetup := by
  apply tables_of_segments (l := High0.lo) (a := High3.lo)
    (b := High5.lo) (c := High8.hi) (r := High10.hi)
  · norm_num [High0.lo,site,RawPrice.twice,B]
  · norm_num [High3.lo,site,RawPrice.twice,B]
  · norm_num [High5.lo,site,RawPrice.twice,B]
  · norm_num [High8.hi,site,RawPrice.twice,B]
  · norm_num [High10.hi,site,RawPrice.twice,B]
  · exact (AtMost.join High3.NORM.verified
    High4.NORM.verified)
  · exact (AtMost.join (AtMost.join (AtMost.join High5.NORM.verified
    High6.NORM.verified)
    High7.NORM.verified)
    High8.NORM.verified)
  · exact (AtMost.join (AtMost.join (AtMost.join (AtMost.join (AtMost.join High3.BOTH.verified
    High4.BOTH.verified)
    High5.BOTH.verified)
    High6.BOTH.verified)
    High7.BOTH.verified)
    High8.BOTH.verified)
  exact (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join (LineFit.join High0.AXIS.verified
    High1.AXIS.verified)
    High2.AXIS.verified)
    High3.AXIS.verified)
    High4.AXIS.verified)
    High5.AXIS.verified)
    High6.AXIS.verified)
    High7.AXIS.verified)
    High8.AXIS.verified)
    High9.AXIS.verified)
    High10.AXIS.verified)

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.low_tables
#check @NearPrice.high_tables
#print axioms NearPrice.low_tables
#print axioms NearPrice.high_tables
