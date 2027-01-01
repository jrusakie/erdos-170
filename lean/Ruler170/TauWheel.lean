module

public import Ruler170.TauSeeds

/-! Los mismos giros en todos los retardos enteros de la regla de cinco puntos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

def Spin.compose (p q : Spin) : Spin :=
  ⟨p.re*q.re-p.im*q.im,p.im*q.re+p.re*q.im⟩
def Spin.reverse (p : Spin) : Spin := ⟨p.re,-p.im⟩

variable {p q : Spin} {s t : ℝ}

theorem Rot.compose (a : Rot p s) (b : Rot q t) :
    Rot (p.compose q) (s+t) := by
  rw [Rot,cos_add,sin_add]
  exact ⟨(a.1.mul b.1).sub (a.2.mul b.2),(a.2.mul b.1).add (a.1.mul b.2)⟩

theorem Rot.reverse (a : Rot p s) : Rot p.reverse (-s) := by
  rw [Rot,cos_neg,sin_neg]
  exact ⟨a.1,a.2.neg⟩

def periods (r : ℕ) : ℕ → Spin
  | 0 => turn stepB r
  | k+1 => (periods r k).compose (turn stepB 400)

theorem periods_ok {r : ℕ} (h : r < 400) (k : ℕ) :
    Rot (periods r k) (((r+400*k:ℕ):ℝ)*Band.stepAngle) := by
  have P : |stepB.mid| ≤ base := by decide +kernel
  induction k with
  | zero =>
    rw [periods,mul_zero,add_zero]
    exact turn_ok step_ok P h.le
  | succ k ih =>
    rw [periods,show r+400*(k+1) = r+400*k+400 by omega,Nat.cast_add,add_mul]
    exact ih.compose (turn_ok step_ok P le_rfl)

def cycleN (n : ℕ) := periods (n%400) (n/400)

theorem cycleN_ok (n : ℕ) : Rot (cycleN n) ((n:ℝ)*Band.stepAngle) := by
  have E := periods_ok (Nat.mod_lt n (by decide : 0 < 400)) (n/400)
  rw [Nat.mod_add_div] at E
  exact E

def cycleZ : ℤ → Spin
  | .ofNat n => cycleN n
  | .negSucc n => (cycleN (n+1)).reverse

theorem cycleZ_ok (i : ℤ) : Rot (cycleZ i) (Band.Ω*((i:ℝ)*dx)) := by
  rw [mul_left_comm,← Band.stepAngle]
  cases i with
  | ofNat n => exact cycleN_ok n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_mul]
    exact (cycleN_ok (n+1)).reverse

def twice := rootTurn.compose rootTurn
def four := twice.compose twice

theorem twice_ok : Rot twice (Band.Ω*(2*Band.s₀)) := by
  have p : 0 < Band.s₀ := by unfold Band.s₀; positivity
  rw [Band.omega,show √0.95/Band.s₀*(2*Band.s₀) = √0.95+√0.95 by field_simp; ring]
  exact rootTurn_ok.compose rootTurn_ok

theorem four_ok : Rot four (Band.Ω*(4*Band.s₀)) := by
  rw [show (4:ℝ)*Band.s₀ = 2*Band.s₀+2*Band.s₀ by ring,mul_add]
  exact twice_ok.compose twice_ok

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @cycleZ_ok
#check @twice_ok
#check @four_ok
#print axioms cycleZ_ok
#print axioms twice_ok
#print axioms four_ok
