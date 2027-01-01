module

public import Ruler170.RawDirection

/-! Test de la distancia de una dirección polinómica a un eje de norma uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def check (amp dotp : ℤ) (r c : ℕ) : Bool :=
  let n : ℤ := unitN
  let m : ℤ := meshN
  decide (10^12 * (((B-knot:ℕ):ℤ)*n*denom^2*2^r + amp*m*2^r - 2*dotp*m*denom)
      ≤ (c:ℤ)^2 * m*n*denom^2*2^r)

theorem check_ok {a p : ℤ} {r c : ℕ} (e : check a p r c = true) :
    dx + (a:ℝ)/(unitN * (denom:ℝ)^2) - 2*((p:ℝ)/(unitN * (denom:ℝ)*2^r))
      ≤ ((c:ℝ)/10^6)^2 := by
  rw [check,decide_eq_true_eq] at e
  have P := unit_pos
  have M := mesh_pos
  have D : (0:ℝ) < denom := by norm_num [denom]
  have E : (10:ℝ)^12 * (((B-knot:ℕ):ℝ)*unitN*denom^2*2^r +
      a*(meshN:ℝ)*2^r - 2*p*meshN*denom) ≤ (c:ℝ)^2 * meshN*unitN*denom^2*2^r := by
    exact_mod_cast e
  rw [show dx = ((B-knot:ℕ):ℝ)/meshN by norm_num [dx,meshN,B,knot,b₀]]
  field_simp
  linarith only [E]

theorem close {d : Triple} {w r c : ℕ} (v : d.valid)
    (n : dot (Forms.step (coordinates w r)) (Forms.step (coordinates w r)) = 1)
    (e : check d.amp (d.partner w) r c = true) :
    Size (√dx • Forms.step (coordinates w r) - d.val) (c / 10^6) := by
  let g := √dx • Forms.step (coordinates w r)
  have G : Signal g := scaled _ (Forms.step_frame _).signal
  have E := G.sub d.regular
  have H : dot g g = dx := by
    unfold g
    rw [mul_dot,dot_mul,n,mul_one,mul_self_sqrt dx_pos.le]
  refine ⟨E,by positivity,?_⟩
  change Spectral.weight (g-d.val) ≤ _
  rw [← square,dot_sub E G d.regular,Shares.symm _ g,Shares.symm _ d.val,
    dot_sub G G d.regular,dot_sub d.regular G d.regular,H,Shares.symm g d.val,
    square,Triple.energy v]
  unfold g
  rw [Triple.inner v]
  linarith only [check_ok e]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.check_ok
#check @RawPrice.close
#print axioms RawPrice.check_ok
#print axioms RawPrice.close
