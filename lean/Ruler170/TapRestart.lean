module

public import Ruler170.TapFive

/-! Reanudación certificada de las dos órbitas en el índice 1400. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def up1400 : ℤ := 654141377161677808397351445
def down1400 : ℤ := 15287215194045730806794385

theorem reached : orbit upSeed 1400 = up1400 ∧ orbit downSeed 1400 = down1400 := by
  decide +kernel

def resume (q z : ℤ) : ℕ → ℤ
  | 0 => z
  | n+1 => q*resume q z n / scale

theorem resume_eq {q z : ℤ} (e : orbit q 1400 = z) (n : ℕ) :
    resume q z n = orbit q (1400+n) := by
  induction n with
  | zero => exact e.symm
  | succ n ih =>
    rw [resume,ih,← Nat.add_assoc]
    rfl

def lateTheta (i : ℕ) := nearest (2^26 * resume downSeed down1400 (2*i-1400)) scale
def lateEta (i : ℕ) := nearest (2^24 * resume upSeed up1400 (2*i-1400)) scale

theorem resumed {s n x y : ℕ} (a : 700 ≤ s)
    (e : check (2^27) lateTheta s n x = true ∧ check (2^30) lateEta s n y = true) :
    Chunk (2^27) thetaEntry s n x ∧ Chunk (2^30) etaEntry s n y := by
  constructor
  · intro j h
    rw [checked e.1 j h,lateTheta,resume_eq reached.2,Nat.add_sub_of_le (by omega)]
    rfl
  intro j h
  rw [checked e.2 j h,lateEta,resume_eq reached.1,Nat.add_sub_of_le (by omega)]
  rfl

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.reached
#check @Cubic.resumed
#print axioms Cubic.reached
#print axioms Cubic.resumed
