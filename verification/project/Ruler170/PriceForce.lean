module

public import Ruler170.PriceMean

/-! Cuatro integrales que bastan para la fuerza con perfiles de signo arbitrario. -/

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

theorem left_price {b : ℝ} (h : b ≤ 0.1602) (f : Test) :
    Spectral.weight (left b f) ≤ 34.52 * weighted f (-4) := by
  rw [left_exact b f f le_rfl (by norm_num)
    (fun _ x ↦ False.elim (x.2.not_ge x.1)) (fun _ _ ↦ rfl)]
  exact mul_le_mul_of_nonneg_right (left_scale h) (intervalIntegral.integral_nonneg
    (by norm_num) (fun _ _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le))

theorem right_price {b : ℝ} (h : 0.16019 ≤ b) (f : Test) :
    Spectral.weight (rightSide b f) ≤ 0.029 * weighted f 4 := by
  rw [right_exact]
  exact mul_le_mul_of_nonneg_right (right_scale h) (intervalIntegral.integral_nonneg
    (by norm_num) (fun _ _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le))

structure Four (u : Front) : Prop where
  response : 4 * flux u.Y (-4) 1.16 ≤ 13.2
  both : 4 * weighted (Borel.both u.P u.Y) (-4) ≤ 28.9
  slope : 4 * flux u.pT 4 1.16 ≤ 680
  autocorr : 4 * weighted u.eta 4 ≤ 190

theorem force_of_four {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (v : u.V ≤ 0.00001622) (q : Four u) {k : Tilt} (p : Profiles k)
    (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loF u.hiF) ≤ 30^2 := by
  obtain ⟨l,r⟩ := begin_bound d
  apply (pair_bound (α := 1.13) (γ := 113/13) p (by linarith only [l]) ev
    (by norm_num) (by norm_num) (by norm_num) L u.loF u.hiF).trans
  have E := left_price r u.loF
  have F := right_price l u.hiF
  unfold Front.loF at E
  unfold Front.hiF at F
  have H := weighted_add (a := 5/2) (b := 5/3) (mean u.law u.Y)
    (Borel.both u.P u.Y) (-4) (by norm_num) (by norm_num)
  have G := weighted_add (a := 31/20) (b := 31/11) (mean u.law u.pT)
    u.eta 4 (by norm_num) (by norm_num)
  unfold Front.loF Front.hiF
  linarith only [E,F,H,G,law_flux d v u.Y (w := -4) (by norm_num),
    law_flux d v u.pT (w := 4) (by norm_num),q.response,q.both,q.slope,q.autocorr]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.left_price
#check @Wide.right_price
#check @Wide.force_of_four
#print axioms Wide.left_price
#print axioms Wide.right_price
#print axioms Wide.force_of_four
