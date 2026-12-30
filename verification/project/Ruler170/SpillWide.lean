module

public import Ruler170.SpillRightCap

/-! Prueba completa del precio lejano sin proyectar sobre los ejes. -/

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

theorem trial_zero (L : Signals) (w d : ℝ) : trial L 0 0 w d = Shares.power L := by
  simp [trial,Shares.power]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
  {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k)
include d ev L

theorem by_power {t : ℝ} (h : t ∈ Icc (0.30:ℝ) 1) (c : Test)
    (ac : Allowed u.b k c) {α γ F n D : ℝ} (a : 1 < α) (b : 1 ≤ (α-1)*(γ-1)) (e : 0 ≤ γ)
    (J : Spectral.weight (left u.b (u.third t - c)) ≤ F)
    (N : n ≤ floorAt u k t 0.00538 c) (P : D ≤ (tier t).2)
    (j : 0 ≤ n) (l : 0 ≤ D) (s : 1.001*(α*F+γ*0.33) ≤ 4*D*n) :
    Reduced u p t := by
  refine ⟨c,0,0,ac,?_⟩
  rw [trial_zero,curve]
  have hb : 0.16 ≤ u.b := le_trans (by norm_num) (begin_bound d).1
  apply (pair_bound p hb ev a b e L _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left J (zero_le_one.trans a.le))
    (mul_le_mul_of_nonneg_left (right_cost d h) e)) (by norm_num : (0:ℝ) ≤ 1.001)).trans
  exact s.trans (mul_le_mul (mul_le_mul_of_nonneg_left P (by norm_num)) N j
    (mul_nonneg (by norm_num) (l.trans P)))

theorem reduced {t : ℝ} (h : t ∈ Icc (0.30:ℝ) 1) : Reduced u p t := by
  obtain ⟨m,M⟩ := distant_tier h.1
  rcases le_total t 0.35 with l|l
  · have H : t ∈ Icc (0.30:ℝ) 0.35 := ⟨h.1,l⟩
    exact by_power d p ev L h (blade u t) (blade_allowed d H)
      (α := 1.57) (γ := 2.76) (by norm_num) (by norm_num) (by norm_num)
      (left_blade d H) (blade_floor d L H) m (by norm_num) (by norm_num) (by norm_num)
  have a : Allowed u.b k 0 := allowed (by intro z; exact le_rfl)
  rcases le_total t 0.51 with r|r
  · have H : t ∈ Icc (0.35:ℝ) 0.51 := ⟨l,r⟩
    exact by_power d p ev L h 0 a (α := 1.4) (γ := 3.5)
      (by norm_num) (by norm_num) (by norm_num) (by rw [sub_zero]; exact left_middle d H)
      (F := 2.2) (middle_floor d k H) (M l) (by norm_num) (by norm_num) (by norm_num)
  have H : t ∈ Icc (0.51:ℝ) 1 := ⟨r,h.2⟩
  exact by_power d p ev L h 0 a (α := 1.32) (γ := 4.125)
    (by norm_num) (by norm_num) (by norm_num) (by rw [sub_zero]; exact left_end d H)
    (F := 3.25) (end_floor d L H) (M l) (by norm_num) (by norm_num) (by norm_num)

theorem point {t : ℝ} (h : t ∈ Icc (0.30:ℝ) 1) : Point u p chosen t :=
  Reduced.point d ⟨(begin_bound d).2.trans (le_trans (by norm_num) h.1),h.2⟩ (reduced d p ev L h)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.trial_zero
#check @Wide.reduced
#check @Wide.point
#print axioms Wide.trial_zero
#print axioms Wide.reduced
#print axioms Wide.point
