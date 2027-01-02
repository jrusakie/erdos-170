module

public import Ruler170.PriceTrains

/-! Transferencia uniforme de los recintos a los dos términos reales no promediados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

def Fits (f : Test) (U : Jets.Track) (j a b : ℝ) :=
  ∀ t ∈ Icc a b, |f.val t - sample U (j+t)| ≤ 4e-12

theorem Fits.box {f : Test} {U : Jets.Track} {g : List Wall} {n i k : ℕ} {a b j x y c : ℝ}
    (h : Fits f U j a b) (v : Verified U g) (e : (⟨n,i,k⟩ : Wall) ∈ g)
    (l : a ≤ x) (r : y ≤ b) (p : edge (tick n) = j+x) (q : edge (tick i) = j+y)
    (m : (k:ℝ)/100 ≤ c) : Boxed f x y c := by
  intro t ht
  have E := h t ⟨l.trans ht.1,ht.2.trans r⟩
  have P : j+t ∈ Icc (edge (tick n)) (edge (tick i)) := by
    rw [p,q]
    exact ⟨add_le_add_right ht.1 j,add_le_add_right ht.2 j⟩
  have D : |sample U (j+t)| + 4e-12 ≤ (k:ℝ)/100 := v _ e (j+t) P
  have H := abs_sub_le (f.val t) (sample U (j+t)) 0
  rw [sub_zero,sub_zero] at H
  linarith only [H,E,D,m]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem auto_fits : Fits u.eta autoT 1 0.05 0.85 := by
  obtain ⟨w,S⟩ := d.stationary
  have p := Gap.slope_entry S d.variation
  intro t ht
  rw [eta_eq,auto_sample]
  exact (p.corr p (ht.2.trans (by norm_num))).trans (by norm_num)

theorem both_fits :
    Fits (Borel.both u.P u.Y) crossT 1 0.05 0.85 ∧
    Fits (Borel.both u.P u.Y) tailT 0 0.85 1.11 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  have l := (begin_bound d).1
  have e : ∀ x ≤ 1, u.Y.val x = Gap.Yinside S P x := by
    intro x h
    rw [exactSource_eq A Z S P] at d
    rw [d.second,Gap.Y_eq S P h]
    rfl
  have y := Gap.response_entry S P
  have p := Gap.slope_entry S P
  constructor
  · intro t h
    rw [both_eq u l _ e ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩,cross_sample]
    have C := y.corr p (t := t) (h.2.trans (by norm_num))
    have D := y.conv p (t := t) (h.2.trans (by norm_num))
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp C,abs_le.mp D]
  intro t h
  rw [both_eq u l _ e ⟨le_trans (by norm_num) h.1,h.2⟩,zero_add,tail_sample,
    Gap.far_zero y.actual p.actual (show 1-u.b < t by linarith only [h.1,l]),zero_add]
  exact (y.conv p (h.2.trans (by norm_num))).trans (by norm_num)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Fits.box
#check @Wide.auto_fits
#check @Wide.both_fits
#print axioms Wide.Fits.box
#print axioms Wide.auto_fits
#print axioms Wide.both_fits
