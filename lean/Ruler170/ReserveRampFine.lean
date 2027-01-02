module

public import Ruler170.ReservePhiAngle

/-! Cotas del exceso al lado izquierdo y de la densidad al lado derecho. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Gap

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem sigma_fine {x : ℝ} (l : 0 ≤ x) (q : x ≤ u.b) :
    (sigma u).val x ≤ 1.94*(u.b-x) + 2e-11 := by
  have B := begin_bound d
  rcases q.eq_or_lt with e|e
  · rw [e,sigma_right d le_rfl,sub_self]
    norm_num
  have p := b_bracket d
  have E := PhiU.est (x := x) ⟨l,by linarith only [q,B.2]⟩
  rw [max_eq_right (sub_nonpos.mpr (q.trans p.1.le))] at E
  rw [sigma,sub_val,add_val,scale_val,add_val,Shift.phi_eq]
  change u.a*(u.h x + u.h (-x)) + Stationary.corr u.h u.h x -
    (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x ≤ _
  rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨by linarith only [l],
    by linarith only [B.2,q]⟩),u.primal.off x (fun p ↦ e.not_ge p.1),
    u.primal.off (-x) (fun p ↦ by linarith only [p.1,l,B.1]),add_zero,mul_zero,zero_add]
  linarith only [E,p.2,(abs_le.mp (phi_close d (x := x) (by linarith only [q,B.2]))).2]

theorem ramp_fine : Ramp u 2.98 3.39 3e-11 := by
  obtain ⟨_,Q⟩ := d.stationary
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro x h
  have B := begin_bound d
  have e : x ∈ Icc (0:ℝ) 0.3202 := ⟨by linarith only [B.1,h.1],by linarith only [B.2,h.2]⟩
  have E : x ≤ 1 := e.2.trans (by norm_num)
  have f : u.a * u.h x + Stationary.corr u.h u.h x = 1 := Q.1.eqn _ ⟨h.1,E⟩
  have n := Q.1.nonneg x
  have z := b_bracket d
  have r : max (x-b₀) 0 ≤ x-u.b := max_le (by linarith only [z.1]) (sub_nonneg.mpr h.1)
  have P := abs_le.mp (phi_close d E)
  constructor
  · linarith only [PhiU.est e,f,r,z.2,h.1,P.2,mul_le_mul_of_nonneg_right (atom_band d).2 n]
  linarith only [PhiL.est e,f,r,z.1,h.1,P.1,mul_le_mul_of_nonneg_right (atom_band d).1 n]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.sigma_fine
#check @Reserve.ramp_fine
#print axioms Reserve.sigma_fine
#print axioms Reserve.ramp_fine
