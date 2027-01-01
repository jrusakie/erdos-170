module

public import Ruler170.SpillChord

/-! Minorante uniforme de la adjunta suavizada, incluso en la cola y para núcleos con átomos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

theorem average_pair (k : Tilt) (f : Test) (t : ℝ) :
    2*(mean k.K f).val t = ∫ z, f.val (t-z) + f.val (t+z) ∂k.K := by
  have E := integral_map (μ := k.K) measurable_neg.aemeasurable
    ((Borel.good f).meas.comp (measurable_const.sub measurable_id) :
      Measurable fun z ↦ f.val (t-z)).aestronglyMeasurable
  rw [k.symm] at E
  have h : Integrable (fun z ↦ f.val (t+z)) k.K :=
    ((Borel.good f).comp (measurable_const.add measurable_id)).integrable _
  change (∫ z, f.val (t-z) ∂k.K) = ∫ z, f.val (t- -z) ∂k.K at E
  simp only [sub_neg_eq_add] at E
  rw [integral_add (mean_int _ _ _) h,← E,two_mul,mean_apply]

theorem pair_lower {k : Tilt} {f : Test} {t a : ℝ}
    (h : ∀ z ∈ Icc (0:ℝ) 0.11, 2*a ≤ f.val (t-z) + f.val (t+z)) :
    a ≤ (mean k.K f).val t := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [average_pair]
  have F : Integrable (fun z ↦ f.val (t+z)) k.K :=
    ((Borel.good f).comp (measurable_const.add measurable_id)).integrable _
  have E : (∫ _ : ℝ, 2*a ∂k.K) ≤ ∫ z, f.val (t-z) + f.val (t+z) ∂k.K := by
    refine integral_mono_ae (integrable_const _) ((mean_int _ _ _).add F) ?_
    filter_upwards [k.band] with z hz
    change 2*a ≤ f.val (t-z) + f.val (t+z)
    rcases le_total 0 z with p | p
    · exact h z ⟨p,hz.2⟩
    rw [add_comm]
    simpa only [sub_neg_eq_add,← sub_eq_add_neg] using
      h (-z) ⟨neg_nonneg.mpr p,by linarith only [hz.1]⟩
  simpa using E

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

open Enclose Stationary

theorem dual_near {x : ℝ} (h : x ∈ Icc (0.19:ℝ) 1) :
    dual.val x - 0.001 ≤ u.W.val x := by
  have f := (begin_bound d).2
  obtain ⟨w,S⟩ := d.stationary
  have q := S.w_close x ⟨by linarith only [f,h.1],h.2⟩
  rw [max_eq_right (le_trans (by norm_num [b₀]) h.1)] at q
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change _ ≤ S.extension.val x
  rw [S.extension_on (by linarith only [h.1]) h.2]
  linarith only [(abs_le.mp q).1]

theorem W_narrow {x : ℝ} (e : x ∈ Icc (0.19:ℝ) 0.46) :
    2.8*x - 0.34 ≤ u.W.val x := by
  have h : x ∈ Icc (0.19:ℝ) 1 := ⟨e.1,e.2.trans (by norm_num)⟩
  have a := Chord.cert Chord.narrow x ⟨(show b₀ ≤ 0.19 by norm_num [b₀]).trans h.1,h.2⟩
    (by simpa only [show edge (19*10^43) = 0.19 by norm_num [edge,Exact.Short.B],
      show edge (46*10^43) = 0.46 by norm_num [edge,Exact.Short.B]] using e)
  norm_num at a
  linarith only [a,dual_near d h]

theorem W_middle {x : ℝ} (e : x ∈ Icc (0.24:ℝ) 0.53) :
    2*x - 0.20 ≤ u.W.val x := by
  have h : x ∈ Icc (0.19:ℝ) 1 := ⟨le_trans (by norm_num) e.1,e.2.trans (by norm_num)⟩
  have a := Chord.cert Chord.middle x ⟨(show b₀ ≤ 0.19 by norm_num [b₀]).trans h.1,h.2⟩
    (by simpa only [show edge (24*10^43) = 0.24 by norm_num [edge,Exact.Short.B],
      show edge (53*10^43) = 0.53 by norm_num [edge,Exact.Short.B]] using e)
  norm_num at a
  linarith only [a,dual_near d h]

theorem W_late {x : ℝ} (e : x ∈ Icc (0.31:ℝ) 1) :
    0.5 ≤ u.W.val x := by
  have h : x ∈ Icc (0.19:ℝ) 1 := ⟨le_trans (by norm_num) e.1,e.2⟩
  have a := (from_box (Data.cert dual_ok Chord.late x
    ⟨(show b₀ ≤ 0.19 by norm_num [b₀]).trans h.1,h.2⟩
    (by rwa [edge_end,show edge (31*10^43) = 0.31 by norm_num [edge,Exact.Short.B]]))).1
  norm_num at a
  linarith only [a,dual_near d h]

theorem W_end_pair {x y : ℝ} (e : x ∈ Icc (0.78:ℝ) 1) (f : y ∈ Icc (0.89:ℝ) 1.11) :
    1 ≤ u.W.val x + u.W.val y := by
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change 1 ≤ S.extension.val x + S.extension.val y
  have X := S.extension_late (t := x) ⟨le_trans (by norm_num) e.1,e.2⟩
  rcases le_total y 1 with q|q
  · have Y := S.extension_late (t := y) ⟨le_trans (by norm_num) f.1,q⟩
    linarith only [X,Y]
  have R := S.tail_rise (x := y) ⟨q,f.2.trans (by norm_num)⟩
  have Y : 0.39 ≤ S.extension.val y := by
    apply le_of_mul_le_mul_left _ S.1.atom_pos
    linarith only [mul_le_mul_of_nonneg_left S.w_end S.1.atom_pos.le,R,f.2,
      (verified_residuals.narrow.toTables.narrow S).1]
  linarith only [X,Y]

theorem U_floor (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) :
    0.5 ≤ (u.U k).val t := by
  apply pair_lower
  intro z hz
  have l := ht.1
  have a := hz.1
  have b := hz.2
  rcases le_total t 0.35 with h|h
  · have X := W_narrow d (x := t-z) ⟨by linarith,by linarith⟩
    have Y := W_narrow d (x := t+z) ⟨by linarith,by linarith⟩
    linarith only [X,Y,l]
  rcases le_total t 0.42 with q|q
  · have X := W_middle d (x := t-z) ⟨by linarith,by linarith⟩
    have Y := W_middle d (x := t+z) ⟨by linarith,by linarith⟩
    linarith only [X,Y,h]
  rcases le_total t 0.89 with r|r
  · exact (show 2*(0.5:ℝ) = 0.5+0.5 by norm_num).trans_le
      (add_le_add (W_late d ⟨by linarith,by linarith⟩) (W_late d ⟨by linarith,by linarith⟩))
  rw [show 2*(0.5:ℝ) = 1 by norm_num]
  have i := ht.2
  exact W_end_pair d ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @pair_lower
#check @W_narrow
#check @W_middle
#check @W_late
#check @W_end_pair
#check @U_floor
#print axioms U_floor
