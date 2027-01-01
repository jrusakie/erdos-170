module

public import Ruler170.GramPulseRamp

/-! La parte no constante del pulso tiene dos transiciones y una cola geométrica. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

def pulseDiff (z : ℝ) :=
  (stopExp (z+dx)-2*stopExp z+stopExp (z-dx))/(8*dx)

theorem pulse_ramp (d : Cell) : E 0 d = pulseDiff (d.val*dx) := by
  rw [pair_symm,E,Band.lag,Fin.val_zero,Nat.cast_zero,sub_zero]
  have x : (d.val:ℝ) ≤ 1415 := by exact_mod_cast (show d.val ≤ 1415 by omega)
  apply tap_ramps (mul_nonneg (Nat.cast_nonneg _) dx_pos.le)
  linarith only [mul_le_mul_of_nonneg_right x dx_pos.le,Band.mesh_upper]

theorem crossing : 238*dx < b₀ ∧ b₀ < 239*dx := by norm_num [dx,b₀]

theorem regular_pulse {z : ℝ} (h : b₀ ≤ z-dx) :
    pulseDiff z = exp (-2*z) * (exp (-2*dx) - 2 + exp (2*dx)) / (8*dx) := by
  have t := dx_pos
  rw [pulseDiff,stopExp,ite_eq_left (by linarith only [h,t]),stopExp,
    ite_eq_left (by linarith only [h,t]),stopExp,ite_eq_left h,
    show -2*(z+dx) = -2*z + -2*dx by ring,show -2*(z-dx) = -2*z+2*dx by ring,
    exp_add,exp_add]
  ring

def pulseCell (d : ℕ) :=
  if d ≤ 237 then 0 else
  if d = 238 then stopExp (239*dx)/(8*dx) else
  if d = 239 then (stopExp (240*dx)-2*stopExp (239*dx))/(8*dx) else
  exp (-2*dx)^d * (exp (-2*dx)-2+exp (2*dx))/(8*dx)

theorem pulse_cell (d : Cell) : E 0 d = pulseCell d.val := by
  rw [pulse_ramp,pulseCell]
  have p := dx_pos
  have l := crossing.1
  have r := crossing.2
  split
  · rename_i h
    have q := mul_le_mul_of_nonneg_right (show (d.val : ℝ) ≤ 237 by exact_mod_cast h) p.le
    rw [pulseDiff,stopExp,ite_eq_right (by linarith only [q,l]),stopExp,ite_eq_right (by linarith only [q,l,p]),
      stopExp,ite_eq_right (by linarith only [q,l,p])]
    ring
  rename_i h
  split
  · rename_i e
    rw [e,Nat.cast_ofNat,pulseDiff,show 238*dx+dx = 239*dx by ring,
      show stopExp (238*dx) = 0 by rw [stopExp,ite_eq_right l.not_ge],
      show stopExp (238*dx-dx) = 0 by rw [stopExp,ite_eq_right (by linarith only [l,p])] ]
    ring
  rename_i g
  split
  · rename_i e
    rw [e,Nat.cast_ofNat,pulseDiff,show 239*dx+dx = 240*dx by ring,
      show stopExp (239*dx-dx) = 0 by rw [stopExp,ite_eq_right (by linarith only [l])],add_zero]
  rename_i k
  have q : 240 ≤ d.val := by omega
  have D := mul_le_mul_of_nonneg_right (show 240 ≤ (d.val:ℝ) by exact_mod_cast q) p.le
  rw [regular_pulse (by linarith only [D,r]),← Real.exp_nat_mul,
    show -2*((d.val:ℝ)*dx) = (d.val:ℝ)*(-2*dx) by ring]

/-- En esta expresión ya no interviene ninguna integral ni primitiva H. -/
def closedTau (d : Cell) :=
  (diagonalTerm 0.6219 - (Gram.margin + 5*Gram.edge^2/(4*gap 0.6219)))*kr 0 d +
    0.6219*(dx*Band.five (Band.lag 0 d)) + pulseCell d.val/(2*0.6219) -
      (5*0.6219^2/gap 0.6219)*Band.D 0 d

theorem closedTau_eq (d : Cell) : closedTau d = tauFive d := by
  rw [closedTau,tauFive,pulse_cell]

theorem closedTau_check {d : Cell} {x : ℤ}
    (h : EntryApprox (2^60 * closedTau d) x 52000000 (2^69)) :
    ProfileBudget.wideTau.tau.At 60 (profileTau 0.6219 d) x := by
  rw [closedTau_eq] at h
  exact tau_of_five h

end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace
#check @pulse_cell
#check @closedTau_check
#print axioms pulse_cell
#print axioms closedTau_check
