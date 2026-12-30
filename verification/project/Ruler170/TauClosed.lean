module

public import Ruler170.TauPulse

/-! Ensamblaje de la diagonal y los tres términos dependientes del retardo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

def left := frac 6219 10000
def diagonal := left*kappaB - frac 1509 12438 - frac 41 1000
def slack := diagonal - frac 8373 1000000
def inverse := solve (exactInt 1) slack 2000
def originB := slack + frac 2433 1000000 - frac 16471125 (10^12) * inverse
def loss := times 5 (left*left) * inverse
def pairCoeff := frac 10000 12438

theorem left_ok : Enc left 0.6219 := by
  have E := frac_ok 6219 10000 (by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat,show (6219:ℝ)/10000 = 0.6219 by norm_num] at E
  exact E

theorem diagonal_ok : Enc diagonal (diagonalTerm 0.6219) := by
  have E := ((left_ok.mul kappa_ok).sub (frac_ok 1509 12438 (by decide))).sub
    (frac_ok 41 1000 (by decide))
  simp only [Int.cast_ofNat] at E
  rw [diagonalTerm,radius,show (0.1509:ℝ)/(2*0.6219) = 1509/12438 by norm_num,
    show (0.041:ℝ) = 41/1000 by norm_num]
  exact E

theorem slack_ok : Enc slack (gap 0.6219) := by
  have E := diagonal_ok.sub (frac_ok 8373 1000000 (by decide))
  simp only [Int.cast_ofNat] at E
  rw [show gap 0.6219 = diagonalTerm 0.6219 - 8373/1000000 by
    unfold gap Gram.margin; ring]
  exact E

theorem inverse_ok : Enc inverse (1/gap 0.6219) := by
  have e := Real.one_sub_sq_div_two_le_cos (x := √0.95)
  rw [sq_sqrt (by norm_num)] at e
  have k : (1-0.95/2)^2 ≤ κ := pow_le_pow_left₀ (by norm_num) e _
  have g : 0.0005 ≤ gap 0.6219 := by
    unfold gap diagonalTerm radius Gram.margin
    linarith only [k]
  have p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0005) g
  have h := exact_ok 1
  rw [Int.cast_one] at h
  apply h.quot slack_ok p
  rw [abs_of_pos (by positivity),Int.cast_ofNat,div_le_iff₀ p]
  linarith only [g]

theorem originB_ok : Enc originB
    (diagonalTerm 0.6219 - (Gram.margin + 5*Gram.edge^2/(4*gap 0.6219))) := by
  have E := (slack_ok.add (frac_ok 2433 1000000 (by decide))).sub
    ((frac_ok 16471125 (10^12) (by decide)).mul inverse_ok)
  simp only [Int.cast_ofNat,Int.cast_pow] at E
  rw [show diagonalTerm 0.6219 - (Gram.margin + 5*Gram.edge^2/(4*gap 0.6219)) =
    gap 0.6219 + 2433/1000000 - 16471125/10^12*(1/gap 0.6219) by
      rw [div_mul_eq_div_div]
      unfold gap Gram.edge
      ring]
  exact E

theorem loss_ok : Enc loss (5*0.6219^2/gap 0.6219) := by
  have E := ((left_ok.mul left_ok).times 5).mul inverse_ok
  rw [Int.cast_ofNat,mul_one_div] at E
  rw [sq]
  exact E

def headAt (d : ℕ) := if d = 0 then originB else exactInt 0

def closed (d : ℕ) :=
  headAt d + left*(mesh*stencil (-(d:ℤ))) + pulse d * pairCoeff -
    loss * grad (-(d:ℤ))

theorem headAt_ok (d : Cell) : Enc (headAt d.val)
    ((diagonalTerm 0.6219 - (Gram.margin + 5*Gram.edge^2/(4*gap 0.6219)))*kr 0 d) := by
  by_cases e : d = 0
  · rw [e,kr,ite_eq_left rfl,mul_one,Fin.val_zero,headAt,ite_eq_left rfl]
    exact originB_ok
  have n : d.val ≠ 0 := fun p ↦ e (Fin.ext p)
  rw [kr,ite_eq_right (Ne.symm e),mul_zero,headAt,ite_eq_right n]
  simpa only [Int.cast_zero] using exact_ok 0

theorem closed_ok (d : Cell) : Enc (closed d.val) (closedTau d) := by
  have c := frac_ok 10000 12438 (by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat,show (10000:ℝ)/12438 = 1/(2*0.6219) by norm_num] at c
  have t := (pulse_ok d).mul c
  rw [mul_one_div] at t
  exact (((headAt_ok d).add (left_ok.mul (mesh_ok.mul (stencil_lag d)))).add t).sub
    (loss_ok.mul (grad_ok d))

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @closed_ok
#print axioms originB_ok
#print axioms inverse_ok
#print axioms closed_ok
